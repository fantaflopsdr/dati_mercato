# -*- coding: utf-8 -*-
"""
mercato.py - raccolta dello STORICO PREZZI per prodotti con sigla/codice (nessuna AI, nessuna chiave).

Cosa fa a ogni run:
  1. Scarica le pagine di ricerca di Subito e Vinted per le query di NICCHIE (smartwatch, fotocamere, obiettivi,
     tastiere/pedali, cuffie, action cam e droni, casa, orologi, console, calcolatrici).
  2. Da ogni titolo ricava una CHIAVE con regole fisse (es. "garmin forerunner 245", "canon eos 5d mark ii",
     "obiettivo nikon 50mm f1.8g", "boss ds-1"). Titoli senza sigla chiara NON vengono tracciati (meglio nessun dato
     che un dato sbagliato). Anche kit (corpo + obiettivo), lotti, ricambi e accessori sono esclusi.
  3. Registra ogni annuncio (prezzo richiesto, prima/ultima volta visto) in dati/annunci.txt.
  4. Per gli annunci che non compaiono piu' nei risultati controlla la pagina dell'annuncio: se e' stato rimosso o
     venduto lo segna come "uscito" (e dopo quanti giorni). NB: sparire dai risultati NON basta, perche' un annuncio
     puo' solo essere scivolato oltre la prima pagina: per questo si controlla la pagina.
  5. Produce dati/prezzi_storici.json (letto dallo scanner) e dati/report.md (per te).

Prezzo di riferimento esportato per ogni chiave ("rif"):
  - "uscita": mediana dei prezzi degli annunci usciti entro 14 giorni (>= 5 casi) - il prezzo a cui la merce si e'
    davvero mossa in fretta;
  - "richiesti": altrimenti 25° percentile dei prezzi richiesti attivi x 0,75 (>= 8 osservazioni);
  - None se i dati non bastano.
Sono PREZZI RICHIESTI, non venduti: lo scanner li usa solo come riferimento prudente e li conferma coi venduti eBay.

Solo librerie: curl_cffi, beautifulsoup4. Nessun token nel codice.
"""
import html
import json
import os
import random
import re
import sys
import time
import unicodedata
import urllib.parse
from datetime import datetime, timezone
from statistics import median

try:
    from curl_cffi import requests as cffi_requests
except ImportError:                      # pragma: no cover
    cffi_requests = None
try:
    from bs4 import BeautifulSoup
except ImportError:                      # pragma: no cover
    BeautifulSoup = None

VERSIONE = "mercato v1.4.2"
DIR_DATI = os.environ.get("DIR_DATI", "dati")
FILE_ANNUNCI = os.path.join(DIR_DATI, "annunci.txt")
FILE_PREZZI = os.path.join(DIR_DATI, "prezzi_storici.json")
FILE_REPORT = os.path.join(DIR_DATI, "report.md")
FILE_NON_RICONOSCIUTI = os.path.join(DIR_DATI, "non_riconosciuti.txt")

DOM_SUBITO = "https://www.subito.it"
DOM_VINTED = "https://www.vinted.it"
PREZZO_MIN, PREZZO_MAX = 5, 3000          # nessun taglio "da affare": servono i prezzi tipici del modello
PAGINE_SUBITO = 1                         # non verificato: pagine successive di Subito (parametro o=N)
PAGINE_VINTED = 2
MAX_CONTROLLI_RUN = 60                    # controlli "annuncio ancora online?" per run
TEMPO_MAX_SEC = 14 * 60                   # il workflow ha timeout 20 min
RISERVA_CONTROLLI_SEC = 3 * 60            # tempo tenuto da parte per i controlli "ancora online?"
PAUSA_MIN, PAUSA_MAX = 0.8, 1.8
GIORNI_USCITA_RAPIDA = 14
MIN_USCITE_RAPIDE = 5
MIN_OSSERVAZIONI_RICHIESTI = 8
MIN_OSSERVAZIONI_EXPORT = 3
SCONTO_RICHIESTI = 0.75
GIORNI_ATTIVO_FINESTRA = 14
GIORNI_CONSERVA_USCITI = 120
GIORNI_CONSERVA_SCADUTI = 30
MAX_RIGHE_ANNUNCI = 20000
MIN_RICONOSCIMENTO = 0.60                 # criterio nicchia: almeno il 60% dei titoli riconosciuti
MIN_ANNUNCI_SETTIMANA = 5                 # criterio nicchia: almeno 5 annunci riconosciuti nuovi a settimana
ORE_SOPRAVVIVENZA = 6                     # criterio nicchia: i sottoprezzati restano online almeno 6 ore
SOGLIA_SOTTOPREZZO = 0.60                 # "sottoprezzato" = prezzo <= 60% della mediana della sua sigla
SOGLIA_IMPLAUSIBILE = 0.40                # sotto il 40% della mediana quasi sempre e' altro (gioco, accessorio): come _filtra
# stesse regole dello scanner per dire "questo sarebbe stato un affare" (sezione fasce di prezzo del report)
MARGINE_AFFARE, PROFITTO_AFFARE, SPED_RIVENDITA = 25.0, 18.0, 6.0
FASCE_PREZZO = [(0, 99), (100, 130), (131, 200), (201, 100000)]

USER_AGENTS = [
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36",
]

# ------------------------------------------------------------------------------
# Query per nicchia: (famiglia, [query Subito], [query Vinted])
# ------------------------------------------------------------------------------
NICCHIE = [
    ("smartwatch", ["garmin forerunner", "garmin fenix", "garmin venu", "garmin vivoactive", "polar vantage", "suunto"],
                   ["garmin forerunner", "garmin fenix", "garmin venu", "garmin vivoactive"]),
    ("gps-bici", ["garmin edge", "garmin etrex", "garmin gpsmap", "garmin zumo", "garmin camper"],
                 ["garmin edge", "garmin etrex", "garmin zumo", "garmin camper"]),
    ("fotocamera", ["canon eos", "nikon reflex", "sony alpha", "fujifilm x", "lumix",
                    "canon ixus", "canon powershot", "sony cyber-shot", "sony rx100", "ricoh gr", "olympus mju",
                    "olympus tg", "fujifilm x100"],
                   ["canon eos", "nikon reflex", "sony alpha",
                    "canon ixus", "canon powershot", "sony cyber-shot", "sony rx100", "ricoh gr", "olympus mju",
                    "fujifilm x100"]),
    ("obiettivo", ["obiettivo canon ef", "obiettivo nikon af", "obiettivo sigma", "obiettivo tamron",
                   "obiettivo 50mm 1.8", "obiettivo samyang", "takumar", "obiettivo m42", "rokkor"],
                  ["obiettivo canon", "obiettivo nikon", "obiettivo sigma", "obiettivo 50mm", "takumar", "objektiv m42"]),
    ("tastiere-pedali", ["pedale boss", "boss made in japan", "roland tastiera", "yamaha psr", "yamaha digital piano"],
                        ["pedale boss", "boss made in japan", "roland tastiera", "yamaha tastiera"]),
    ("cuffie", ["cuffie sony wh", "bose quietcomfort", "sennheiser hd", "beyerdynamic dt"],
               ["cuffie sony", "bose quietcomfort", "sennheiser"]),
    ("action-cam-droni", ["gopro hero", "dji mavic", "dji mini", "dji osmo", "dji mic"],
                         ["gopro hero", "dji"]),
    # v1.3: tolte le query "casa" (Dyson/Bimby/Roomba/Folletto: pesanti e piene di accessori) e Seiko (modificati/franken)
    ("orologi", ["casio g-shock", "casio edifice"],
                ["g-shock", "casio vintage"]),
    ("console", ["playstation 4 slim", "playstation 2 slim", "nintendo switch", "nintendo 3ds", "game boy advance",
                 "nintendo ds lite", "xbox 360", "psp"],
                ["playstation 4", "nintendo switch", "game boy", "nintendo ds", "psp"]),
    ("calcolatrici", ["calcolatrice hp 48", "hp 50g", "hp 41cv", "hp 15c", "calcolatrice ti 84", "ti-nspire", "casio fx"],
                     ["calcolatrice hp", "calcolatrice texas", "calcolatrice casio", "taschenrechner hp"]),
    # v1.3: nicchie candidate (ricerca di mercato): in prova per 2 settimane
    ("minidisc", ["minidisc sony", "walkman minidisc"],
                 ["minidisc sony", "baladeur minidisc"]),
    ("walkman", ["walkman sony", "discman sony"],
                ["walkman sony", "discman"]),
    ("registratori", ["zoom h4n", "zoom h5", "zoom h1n", "tascam dr"],
                     ["zoom h4n", "tascam"]),
    ("fluke", ["fluke", "multimetro fluke"],
              ["fluke"]),
    ("radio", ["radio sony onde corte", "grundig satellit", "tecsun"],
              ["sony icf", "grundig satellit"]),
    ("tavolette", ["wacom intuos pro", "tavoletta wacom"],
                  ["wacom intuos"]),
    ("tastiere-pc", ["hhkb", "realforce", "tastiera filco"],
                    ["hhkb", "realforce"]),
]

# ------------------------------------------------------------------------------
# Riconoscimento della chiave dal titolo (regole fisse, niente AI)
# ------------------------------------------------------------------------------
ESCLUDI = (
    "ricambi", "ricambio", "rotto", "rotta", "rotte", "non funzionante", "non funziona", "guasto", "guasta",
    "per pezzi", "per parti", "difettos", "solo scatola", "scatola vuota", "lotto", "stock", "bundle", "coppia",
    "compatibile", "compatibili", "teleconverter", "moltiplicatore", "cuscinetti", "ear pads", "solo gioco", "solo giochi",
)
# titoli che INIZIANO cosi' sono accessori ("Caricabatterie Garmin Forerunner 245"), non il prodotto
ACCESSORI_INIZIO = (
    "batteria", "batterie", "caricabatterie", "caricatore", "cavo", "cinturino", "cinturini", "custodia", "cover",
    "borsa", "tracolla", "paraluce", "filtro", "filtri", "tappo", "supporto", "staffa", "culla", "adattatore", "anello", "manuale",
    "pellicola", "vetro", "protezione", "box", "scatola", "alimentatore", "pedaliera", "libro", "spazzola",
    "tubo", "testina", "gioco", "giochi", "elica", "eliche", "gimbal", "controller", "joypad",
)
KIT_PAROLE = ("kit", "con obiettivo", "+ obiettivo", "con 18", "18-55", "18-135", "18-105", "24-105", "24-70", "28-70",
              "objetivo", "objectif", "objektiv", "obiettivi", "lens", "nikkor", "zoom")

# --- v1.3: esclusioni multilingua (Vinted estero) ------------------------------------------------------------
# Parole intere (non pezzi di parola: "casse" non deve colpire "cassette"). Titolo gia' normalizzato (senza accenti).
_RE_ESCLUDI_PAROLE = re.compile(r"\b(?:" + "|".join([
    # rotto / per pezzi
    r"defekt\w*", r"defect\w*", r"kaputt", r"casse", r"cassee?s?", r"roto", r"rota", r"averiad[oa]", r"estragad[oa]",
    r"avariad[oa]", r"ersatzteile?", r"spare parts?", r"for parts", r"pour pieces?", r"para piezas", r"para pecas",
    r"not working", r"ne fonctionne pas", r"funktioniert nicht", r"no funciona", r"hors service",
    # lotti
    r"lot", r"lots", r"lote", r"lotes", r"konvolut", r"paquete",
    # manuali, scatole, solo accessori
    r"manuel d\w*", r"user manual", r"manual de \w+", r"handbuch", r"bedienungsanleitung", r"leerhulle\w*",
    r"boite vide", r"caja vacia", r"leere? (?:box|ovp|schachtel)", r"empty box", r"sans compteur",
    r"ohne kamera", r"sans camera", r"sin camara", r"solo scatola", r"only box", r"box only", r"nur ovp",
    # repliche
    r"replica", r"fake", r"copia",
]) + r")\b")

# Parole che indicano che l'oggetto E' un pezzo, in qualunque punto del titolo ("Boccale Bimby TM6", "Dyson Airwrap
# Aufsatz"). Non contano se precedute da "con/mit/avec/with/e/+/inclus..." ("Bimby TM6 + secondo boccale").
_ACCESSORI_OVUNQUE = [
    # cucina / casa (Bimby, Dyson)
    r"spatola", r"boccale", r"cestello", r"varoma", r"coperchio", r"guarnizione", r"lama", r"coltello",
    r"copo", r"tampa", r"tapa", r"cuchilla", r"carcasa", r"couvercle", r"deckel", r"brosse", r"buse",
    r"bocchetta", r"spazzola", r"bac", r"bloc moteur", r"aufsatz\w*", r"embout\w*", r"affetta\w*", r"spiralizer",
    r"valigetta", r"faceplates?", r"screen protector", r"band", r"armband", r"correa", r"pulseira",
    r"placa", r"platine", r"mainboard", r"motherboard", r"scheda madre", r"clamp", r"halterung", r"cage",
    r"grip", r"poignee", r"tripod", r"treppiede", r"stativ", r"vetro temperato", r"guscio", r"scocca", r"kit supporti?", r"puntali", r"capsul[ae]",
]
# Parole generiche ("accessori", "Zubehor", "caricatore"): indicano un accessorio solo se aprono il titolo (prime
# 2 parole: "Accessoires Garmin vivoactive 6", "Ensemble accessoires DJI Mini 2"). Piu' avanti di solito descrivono
# la dotazione ("Garmin Edge 830 OVP Zubehor", "Nikon D5300 ... accessoires inclus").
_ACCESSORI_GENERICI = [
    r"accessori", r"accessorio", r"accessoires?", r"accesorios?", r"acessorios?", r"zubehor", r"ladekabel",
    r"radiocomando", r"telecomando", r"telecommande", r"manette", r"mando", r"filtri", r"filters?", r"filtres?",
    r"battery", r"akku", r"bateria", r"strap",
    r"ladegerat", r"netzteil", r"chargeur", r"cargador", r"carregador", r"skin", r"sticker", r"adesivi?",
]
_RE_ACCESSORI_OVUNQUE = re.compile(r"(?<![\w-])(" + "|".join(_ACCESSORI_OVUNQUE) + r")(?![\w-])")
_RE_ACCESSORI_GENERICI = re.compile(r"^(?:[\w.'-]+\s+)?(" + "|".join(_ACCESSORI_GENERICI) + r")(?![\w-])")
_RE_CON_PRIMA = re.compile(r"(?:\b(?:con|com|mit|avec|with|and|e|und|et|y|piu|plus|mas|inkl\w*|incl\w*|inclus\w*|"
                           r"compreso|comprese|di|originale|originali|nuovo|nuova|tutti|tutte|i suoi|suoi|suo)\b|[+&])"
                           r"\s*(?:[\w.,'&-]+\s+){0,2}$")
# "senza giochi", "sans manette ni jeux": tolti prima dei controlli (dicono cosa NON c'e')
_SENZA_COSA = (r"(?:giochi|jeux|juegos|spiele|games|manettes?|mando|controller|joypad|cargador|chargeur|caricatore|"
               r"scatola|boite|box|ovp)")
_RE_SENZA = re.compile(r"\b(?:senza|sans|sin|ohne|without)\s+(?:[\w.]+\s+){0,3}?" + _SENZA_COSA +
                       r"(?:\s*(?:,|ni|ne|e|o|y|ou|und|oder|or|nor)\s+(?:[\w.]+\s+){0,2}?" + _SENZA_COSA + r")*\b")
# titoli che INIZIANO cosi' (altre lingue): sono accessori
ACCESSORI_INIZIO_ESTERO = (
    "bracelet", "armband", "correa", "pulseira", "strap", "chargeur", "cargador", "ladekabel", "cable", "etui",
    "housse", "funda", "estuche", "coque", "case ", "hulle", "tasche", "sacoche", "bolsa", "protection", "protector",
    "film ", "verre", "glas", "support", "halterung", "soporte", "telecommande", "manette", "mando", "kit ",
    "set ", "lade", "netzteil", "akku", "batterie", "bateria", "joy-con", "joycon", "joy con", "puntali",
)
# "per/pour/fur/para/for <marca>": accessorio compatibile (ma un OBIETTIVO "per Canon" e' l'attacco: vedi chiave_codice)
_MARCHE_COMPATIBILI = (r"garmin|canon|nikon|sony|dji|gopro|dyson|bimby|thermomix|vorwerk|nintendo|switch|playstation|"
                       r"ps[1-5]|psp|xbox|hp|casio|boss|fluke|wacom|zoom|tascam|fuji\w*|pentax|minolta|olympus|"
                       r"bose|sennheiser|beyerdynamic|polar|suunto|game ?boy|ds|3ds|seiko|roland|yamaha")
# tra "per" e la marca puo' esserci solo un nome di apparecchio ("pour montre Garmin"), non "per chitarra Boss"
_RE_PER_MARCA = re.compile(r"\b(?:per|pour|fur|para|for|compatibile|compatible|kompatibel)\s+(?:(?:montre|watch|uhr|reloj|"
                           r"orologio|drone|drohne|aspirateur|aspiradora|aspirapolvere|robot|console|consola|appareil|"
                           r"camera|kamera|fotocamera|calcolatrice|la|le|il|lo|die|den|el|the)\s+){0,2}(?:"
                           + _MARCHE_COMPATIBILI + r")\b")


def _e_accessorio(t):
    """True se il titolo (normalizzato) descrive un accessorio o un pezzo, non l'apparecchio."""
    if t.startswith(ACCESSORI_INIZIO) or t.startswith(ACCESSORI_INIZIO_ESTERO) or _RE_ACCESSORI_GENERICI.search(t):
        return True
    for m in _RE_ACCESSORI_OVUNQUE.finditer(t):
        if not _RE_CON_PRIMA.search(t[:m.start()]):
            return True
    return False


def _norm(t):
    t = unicodedata.normalize("NFKD", str(t or "")).encode("ascii", "ignore").decode("ascii").lower()
    t = re.sub(r"[_/]+", " ", t)
    return re.sub(r"\s+", " ", t).strip()


def _romano(s):
    return {"1": "i", "2": "ii", "3": "iii", "4": "iv", "5": "v", "6": "vi", "7": "vii"}.get(s, s)


def _mark(m):
    return f" mark {_romano(m)}" if m else ""


def _gen(m):
    """Generazione senza la parola 'mark' (Sony A7 II, Nikon Z6 II)."""
    return f" {_romano(m)}" if m else ""


# --- smartwatch ---------------------------------------------------------------
_GARMIN_UNICHE = r"forerunner|fenix|vivoactive|vivosmart|vivomove|instinct|venu"
_GARMIN_SERVE_MARCA = r"edge|approach|descent|swim|lily|marq|enduro|epix|tactix"
_RE_GARMIN = re.compile(
    r"\b(?P<linea>" + _GARMIN_UNICHE + r"|" + _GARMIN_SERVE_MARCA + r")\s*-?\s*"
    r"(?P<mod>sq\s*2?|x\d|\d{1,4}[a-z]?)\b(?:\s+(?P<var>music|plus|solar|pro|sapphire|mk2|mkii|amoled|dual power))?"
)
_RE_POLAR = re.compile(r"\bpolar\b(?:\s+\w+){0,2}?\s+(vantage\s*[vm]\d?|ignite\s*\d?|grit\s*x\s*(?:pro)?|pacer\s*(?:pro)?"
                       r"|m\d{3}|v\d{3}|a\d{3})\b")
_RE_SUUNTO = re.compile(r"\bsuunto\b(?:\s+\w+){0,2}?\s+(ambit\s*\d?|spartan\s*(?:sport|ultra|trainer)?|9\s*peak\s*pro|9\s*peak|9(?:\s*baro)?|"
                        r"7|5|3|core|traverse|vertical)\b")


_RE_GARMIN_GPS = re.compile(r"\b(etrex|gpsmap|oregon|montana)\s*-?\s*(\d{2,3}[a-z]{0,3}|touch\s*\d{2}|"
                            r"(?:legend|vista|summit|venture)\s*(?:hcx|hc|cx|h)?)\b")
# navigatori moto (Zumo) e camper (Camper): "zumo 396 lmt-s" -> "garmin zumo 396", "zumo xt 2" -> "garmin zumo xt2"
_RE_GARMIN_NAVI = re.compile(r"\b(zumo|camper)\s*-?\s*(xt\s*-?\s*2|xt|\d{3,4})(?![0-9])")
_RE_EDGE_EXPLORE = re.compile(r"\bedge\s*-?\s*(explore)r?\s*(2)?\b")
_RE_EPIX = re.compile(r"\bepix\s*(pro)?\s*(?:\(?\s*gen(?:eration|erazione)?\.?\s*(\d)\s*\)?|(\d)(?:\s*gen\w*)?)?(?:\s*(sapphire))?")


def _gps(t):
    """Garmin eTrex / GPSMAP / Oregon / Montana / Zumo / Camper (gli Edge li riconosce _smartwatch: famiglia decisa in chiave_codice)."""
    if "garmin" not in t and not re.search(r"\b(etrex|gpsmap|zumo)\b", t):
        return None
    m = _RE_GARMIN_NAVI.search(t)
    if m:
        return f"garmin {m.group(1)} " + re.sub(r"[\s-]+", "", m.group(2))
    m = _RE_GARMIN_GPS.search(t)
    if m:
        mod = re.sub(r"\s+", " ", m.group(2))
        return f"garmin {m.group(1)} {mod}"
    return None


def _smartwatch(t):
    t = re.sub(r"\b(fenix)\s*-?\s*(\d)\s+([sx])\b", r"\1 \2\3", t)       # v1.4.1: "fenix 6 S" -> "fenix 6s"
    t = re.sub(r"\b(venu)\s*-?\s*(\d)\s+(s)\b", r"\1 \2\3", t)
    t = re.sub(r"\b(peak|baro)\s*9\b", r"9 \1", t)                        # "suunto peak 9 pro" -> "9 peak pro"
    if "garmin" in t:
        m = _RE_EDGE_EXPLORE.search(t)
        if m:
            return "garmin edge explore" + (" 2" if m.group(2) else "")
        m = _RE_EPIX.search(t)
        if m and (m.group(2) or m.group(3) or m.group(1)):
            gen = m.group(2) or m.group(3) or ""
            return "garmin epix" + (" pro" if m.group(1) else "") + (f" {gen}" if gen else "") + \
                (" sapphire" if m.group(4) else "")
    if "garmin" in t or re.search(r"\b(" + _GARMIN_UNICHE + r")\b", t):
        for m in _RE_GARMIN.finditer(t):
            linea = m.group("linea")
            if linea in _GARMIN_SERVE_MARCA.split("|") and "garmin" not in t:
                continue
            mod = re.sub(r"\s+", " ", m.group("mod")).strip()
            var = m.group("var")
            var = {"mkii": "mk2"}.get(var, var)
            return f"garmin {linea} {mod}" + (f" {var}" if var else "")
    m = _RE_POLAR.search(t)
    if m:
        return "polar " + re.sub(r"\s+", " ", m.group(1)).strip()
    m = _RE_SUUNTO.search(t)
    if m:
        return "suunto " + re.sub(r"\s+", " ", m.group(1)).strip()
    return None


# --- fotocamere ---------------------------------------------------------------
_RE_CANON = re.compile(
    r"\bcanon\b(?:\s+\w+){0,2}?\s*(?:eos\s*-?\s*)?(?:(?<=eos)|(?<=eos )|(?<=eos-)|(?<![a-z0-9]))"
    r"(?P<m>\d{1,2}d[sx]?|\d{3,4}d|"
    # v1.4.2: R100, R10, R50 anche staccati ("EOS R 100", "R-100"); non "R 24-105" o "R 50mm" (obiettivo del kit)
    r"(?:rp|r\s?-?\s?(?:100|50|10|[135678])[a-z]?(?![a-z0-9])(?!\s*(?:-\s*\d|mm))|r\d{1,2}[a-z]?|r)(?![a-z0-9])|"
    r"m\d{1,2}(?![a-z0-9])|1d[xs]?)"
    r"(?:\s*mark\s*(?P<mk>iv|iii|ii|i|[1-5]))?"
)
_RE_EOS_PELLICOLA = re.compile(r"\beos\s*-?\s*(\d{1,4})\s?(n|v|qd|e|ix)?(?![a-z0-9])")      # EOS 500N, 10 QD, 300V
_RE_POWERSHOT = re.compile(r"\bpowershot\b\s*(g\s?\d{1,2}\s?x?(?:\s*mark\s*(?:iii|ii|iv|[2-4]))?|sx\s?\d{2,3}\s?(?:hs|is)?|"
                           r"s\d{2,3}|ixus\s?\d{2,3})")
# v1.4: compatte (digicam) anche senza la parola "PowerShot"
_RE_CANON_G = re.compile(r"\bg\s?(\d{1,2})\s?x(?:\s*mark\s*(?P<mk>iii|ii|iv|[2-4]))?(?![a-z0-9])")      # G7X Mark II
_RE_CANON_PS = re.compile(r"\bpowershot\s*(?:(g)\s?(\d{1,2})(?![a-z0-9])|(s
