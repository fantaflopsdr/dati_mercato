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
v1.6.0: compatte a pellicola e digitali "cult" (Olympus mju/XA/Trip/Pen, Konica Big Mini/Hexar, Yashica T/Electro,
Contax T/TVS, Ricoh GR1/R1, Fuji Natura/Klasse/Tiara/F31fd, Nikon 35Ti/L35AF, Minolta TC-1, Leica Mini, Rollei 35,
Minox 35, Canonet...) riconosciute prima del controllo kit; famiglia di ricerca nuova "fotocamera-pellicola".
v1.6.1: Konica Big Mini zoom (BM-311Z, BM-510Z...) e Big Mini Jr (BM-20) esclusi.
v1.6.2: Kindle Paperwhite/Oasis con la generazione scritta come numero semplice ("Paperwhite 11", "Oasis 10").
v1.6.3: Vinted letto dall'API del catalogo (come il monitor) invece che dalla pagina HTML; sessione con le intestazioni del browser imitato.
v1.6.4: Vinted piu' lento (2.5-4 s tra le richieste, 1 pagina) e conteggio delle risposte vuote nel report.
v1.6.5: solo misura, una volta: confronta 5 ricerche Vinted in 5 modi e scrive dati/diagnosi_vinted.txt. La raccolta non cambia.
v1.6.6: Vinted di nuovo dalla pagina del catalogo, ma con la sessione coerente della 1.6.3 (cookie della home, intestazioni
        del browser imitato, niente User-Agent a caso) e il ritmo della 1.6.4. Misurato il 21/12: da GitHub (server a
        Seattle) l'API dichiara 0 annunci per ricerche che la pagina mostra piene (96). Anche il controllo
        "ancora online?" degli annunci Vinted usa la stessa sessione.
v1.6.7: Yashica Electro 35: "MC Electro 35" va nella chiave mc (prima finiva in electro 35), "35 Electro Professional"
        riconosciuta, chiavi separate per GX, GL, CCN e FC (prima finivano in electro 35).
v1.6.8: tetto righe di annunci.txt da 26000 a 40000 (era pieno: gli attivi restavano 7 giorni invece di 14). Pellicola:
        "mju zoom105" esclusa come le altre zoom, "mju-ll" = mju II, Big Mini "VOM-311Z" esclusa, "stickers" = accessorio.
v1.6.9: Nikon L35AF2 e L35AF3 riconosciute (prima la AF3 finiva tra gli obiettivi 35mm f2.8), L35AW a parte.
        "Contax TVS Digital" con chiave propria (prima finiva nella TVS a pellicola). Leica Mini: flash CF D, custodie vendute
        da sole, paline GLS e prismi GMP (strumenti da topografo) non sono piu' presi per la fotocamera.
        Canon Prima Mini II con chiave propria (prima era insieme alla Prima Mini, che vale la meta').
        Rollei 35: "35S", "35T", "35SE" scritti attaccati riconosciuti, 35 B (Triotar) a parte, prospetti esclusi.
        Minox 35: chiavi per GSE, GS, MB, MDC, AL, GT-S, GT-X; dorso datario D-35, flash e manuali esclusi.
        Canon Demi EE17 e Canon Dial 35 con chiave propria; "demi-format" (mezzo formato) non e' piu' preso per la Demi.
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

VERSIONE = "mercato v1.6.9"
DIR_DATI = os.environ.get("DIR_DATI", "dati")
FILE_ANNUNCI = os.path.join(DIR_DATI, "annunci.txt")
FILE_PREZZI = os.path.join(DIR_DATI, "prezzi_storici.json")
FILE_REPORT = os.path.join(DIR_DATI, "report.md")
FILE_NON_RICONOSCIUTI = os.path.join(DIR_DATI, "non_riconosciuti.txt")

DOM_SUBITO = "https://www.subito.it"
DOM_VINTED = "https://www.vinted.it"
PREZZO_MIN, PREZZO_MAX = 5, 3000          # nessun taglio "da affare": servono i prezzi tipici del modello
PAGINE_SUBITO = 1                         # non verificato: pagine successive di Subito (parametro o=N)
PAGINE_VINTED = 1                         # v1.6.4: 96 annunci piu' recenti bastano con una run ogni ora
MAX_CONTROLLI_RUN = 60                    # controlli "annuncio ancora online?" per run
TEMPO_MAX_SEC = 14 * 60                   # il workflow ha timeout 20 min
RISERVA_CONTROLLI_SEC = 3 * 60            # tempo tenuto da parte per i controlli "ancora online?"
PAUSA_MIN, PAUSA_MAX = 0.8, 1.8
PAUSA_VINTED_MIN, PAUSA_VINTED_MAX = 2.5, 4.0   # v1.6.4: Vinted piu' lento, come il monitor sul telefono
VINTED_DIAG = {}                          # v1.6.4: risposte vuote dell'API (per il report)
GIORNI_USCITA_RAPIDA = 14
MIN_USCITE_RAPIDE = 5
MIN_OSSERVAZIONI_RICHIESTI = 8
MIN_OSSERVAZIONI_EXPORT = 3
SCONTO_RICHIESTI = 0.75
GIORNI_ATTIVO_FINESTRA = 14
GIORNI_CONSERVA_USCITI = 120
GIORNI_CONSERVA_SCADUTI = 30
MAX_RIGHE_ANNUNCI = 40000                 # v1.6.8: a 26000 (pieno dal 22/12) gli attivi restavano solo 7 giorni su 14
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
    # v1.6.0: compatte a pellicola (e qualche digicam). Solo le QUERY stanno sotto "fotocamera-pellicola": le chiavi
    # trovate sono di famiglia "fotocamera" (chiave_codice), quindi il monitor le riconosce gia' nella categoria
    # Vinted delle fotocamere. Il monitor fa queste ricerche solo se aggiunge la nicchia "fotocamera-pellicola".
    ("fotocamera-pellicola", ["fotocamera analogica", "macchina fotografica analogica", "yashica", "konica", "olympus xa",
                    "olympus trip", "rollei 35", "contax"],
                   ["fotocamera analogica", "compatta 35mm", "yashica", "konica", "olympus xa", "olympus trip",
                    "olympus pen", "rollei 35", "contax", "kyocera", "fujifilm tiara", "nikon lite touch",
                    "pentax espio", "minox", "canonet", "leica mini", "fujifilm natura", "finepix f31"]),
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
    # v1.5.0: nicchie IN OSSERVAZIONE (19/12, prova generale di 1-2 settimane): nessun avviso, solo dati.
    # Hanno nomi di famiglia nuovi: il monitor usa solo le sue nicchie, quindi non le cerca e non le avvisa.
    ("misure", ["leica disto", "bosch glm", "livella laser bosch", "termocamera flir"],
               ["leica disto", "bosch glm", "bosch gll", "flir"]),
    ("sport-altri", ["coros", "polar grit", "polar pacer", "wahoo elemnt"],
                    ["coros", "polar", "suunto", "wahoo"]),
    ("gps-outdoor", ["garmin inreach", "garmin oregon", "garmin montana"],
                    ["garmin gpsmap", "garmin inreach", "garmin oregon"]),
    ("cuffie-hifi", ["akg k", "sennheiser hd 6", "beyerdynamic dt 990"],
                    ["beyerdynamic", "akg k"]),
    ("ereader", ["kindle paperwhite", "kindle oasis", "kobo"],
                ["kindle paperwhite", "kindle oasis", "kobo"]),
    ("ipod", ["ipod classic", "ipod nano", "ipod video"],
             ["ipod classic", "ipod nano"]),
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
    r"stickers", r"aufkleber",   # v1.6.8: "olympus xa stickers"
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
            mod = re.sub(r"^sq\s*2$", "sq 2", mod)                      # v1.4.3: "sq2" e "sq 2" sono lo stesso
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
_RE_CANON_PS = re.compile(r"\bpowershot\s*(?:(g)\s?(\d{1,2})(?![a-z0-9])|(sx|s|a|d|elph)\s?(\d{2,4})\s?(hs|is)?(?![a-z0-9]))")
_RE_IXUS = re.compile(r"\b(?:ixus|elph)\s?(\d{2,4})\s?(hs|is|wireless)?(?![a-z0-9])")
_RE_SONY_DSC = re.compile(r"\b(?:dsc\s?-?\s?|cyber\s?-?\s?shot\s+)(hx|wx|w|tx|t|h|s|p|v|qx)\s?-?\s?(\d{1,4})([a-z]?)(?![a-z0-9])")
_RE_RICOH_GR = re.compile(r"\bgr\s*(digital(?:\s*(?:iv|iii|ii|[2-4]))?|iii\s?x|iii|ii|iv|[2-4]x?)?(?![a-z0-9])")
_RE_OLYMPUS = re.compile(r"\b(tg\s?-?\s?\d{1,2}|(?:mju|mu)\s*-?\s*(?:ii|2)(?![a-z0-9])|(?:mju|mu)\s+zoom(?:\s*\d{2,3})?|"
                         r"e\s?-?\s?(?:m|pl|p)\s?\d{1,2}(?:\s*mark\s*(?:iv|iii|ii|[2-4]))?|pen\s?-?\s?f)(?![a-z0-9])")
_RE_FUJI_COMPATTA = re.compile(r"\b(x\s?(?:10|20|30|70)|xf\s?10|xq\s?[12])(?![a-z0-9])")
_RE_PELLICOLA_COMPATTE = re.compile(r"\b(?:(yashica)\s+(?:t\s?-?\s?([2-5])|t\s?af)|(contax)\s+(t[2-3]|tvs(?:\s*(?:ii|iii))?))(?![a-z0-9])")
_RE_COOLPIX = re.compile(r"\bcoolpix\b\s*([a-z]{1,2}\s?\d{2,4}[a-z]?)\b")
_RE_NIKON = re.compile(r"\b(d(?:\d{2,4}[a-z]?|[1-6][sxh]?)|(?<!nikkor )z\s?\d{1,2}[a-z]?(?!\s*mm)|df)\b(?:\s*(?P<mk>ii|iii|2|3))?")
_RE_SONY = re.compile(
    r"\b(a\d{4}|a[2-9]\d0|a7(?:\s?[rsc])?|a9|a1|zv-?e?\d{1,2}|rx\d{2,3}[a-z]*|nex-?\d{1,2}[a-z]?)"
    r"(?:\s*(?P<mk>vii|vi|v(?![a-z0-9])|iv|iii|ii|[2-4]))?(?![a-z0-9])"
)
_RE_FUJI = re.compile(r"\b(x-?(?:t|e|h|s|pro|a|m)\d{1,2}[a-z]?|x100[a-z]?)\b")
_RE_LUMIX = re.compile(r"\blumix\b(?:\s+\w+){0,2}?\s+(?:dmc|dc)?-?\s?(g[hx]?\d{1,2}[a-z]?|lx\d{1,2}|tz\d{2,3}|fz\d{2,4}(?:\s?ii)?|s\d[a-z]?)\b")
_RE_LENTE = re.compile(r"\b\d{2,3}\s*(?:-\s*\d{2,3})?\s*mm\b")


_RE_ADATTATORE = re.compile(r"\b(?:adapt\w*|adatt\w*|adaptador\w*|mount|ef\s*-?\s*eos\s*-?\s*[rm])\b")


# --- v1.6.0: compatte a pellicola (obiettivo fisso) ----------------------------------------------------
# Hanno sempre "35mm" o "f2.8" nel titolo: per questo si riconoscono PRIMA del controllo kit/obiettivo di
# _fotocamera_corpo (che scarterebbe "Olympus mju II 35mm"). Le versioni ZOOM valgono poco: escluse
# (la mju II Zoom 80 ha la sua chiave in _casi_speciali).
_RE_PELL_ZOOM = re.compile(r"\bzoom\d{0,3}\b|\bbm\s?[56]10\s?z\b|\b\d{2,3}\s?-\s?\d{2,3}\s?mm\b")


def _compatte_pellicola(t):
    u = re.sub(r"\s+", " ", re.sub(r"[^a-z0-9.]+", " ", t)).strip()      # "bm-300" -> "bm 300", "[mju:]" -> "mju"
    if _RE_PELL_ZOOM.search(u):
        return None
    def c(rx):
        return re.search(rx, u)
    if c(r"\bolympus\b|\bmju\b|\bstylus epic\b"):
        if c(r"\bmju\s?(?:ii|2|ll)\b|\bstylus epic\b"):   # v1.6.8: anche "mju-ll" (II scritto con due elle)
            return "olympus mju ii"
        m = c(r"\bxa\s?([1-4])?\b")
        if m and "olympus" in u:
            return "olympus xa" + (m.group(1) or "")
        if c(r"\btrip\s?35\b"):
            return "olympus trip 35"
        m = c(r"\b35\s?(rc|rd)\b")
        if m and "olympus" in u:
            return "olympus 35 " + m.group(1)
        m = c(r"\bpen\s?(ees|ee)\s?([23])?\b")
        if m:
            return "olympus pen " + m.group(1) + ("-" + m.group(2) if m.group(2) else "")
        if (c(r"\bmju\s?(?:i|1)?\b(?!\s?(?:ii|iii|2|\d))") and not c(r"\bmju\s?\d{3,4}")
                and not c(r"\b(?:tough|sw|digital|megapixel|mp)\b")):
            return "olympus mju i"
        return None
    if c(r"\bkonica\b|\bbig mini\b|\bhexar\b"):
        if c(r"\bhexar\b") and not c(r"\bhexar\s?rf\b|\bhexanon\b"):
            return "konica hexar af"
        if c(r"\bbig\s?mini\b"):
            if c(r"\bneo\b|\bbm\s?s|\b(?:bm|vom)?\s?\d{3}\s?z\b|\bbm\s?20\b|\bjr\b|\bjunior\b"):   # v1.6.1: zoom (311Z, 510Z...) e Big Mini Jr
                return None
            return "konica big mini hg" if c(r"\bhg\b|\bbm\s?300\b") else "konica big mini"
        return None
    if c(r"\bespio\s?mini\b") or (c(r"\bpentax\b") and c(r"\buc\s?1\b")):
        return "pentax espio mini"
    if c(r"\byashica\b"):
        if c(r"\bmc\s?electro\b"):   # v1.6.7: "Yashica MC Electro 35" = Electro 35 MC (vale meno)
            return "yashica electro 35 mc"
        if c(r"\b35\s?electro\s?professional\b|\belectro\s?35\s?professional\b"):   # v1.6.7
            return "yashica electro 35 professional"
        m = c(r"\belectro\s?35\s?(gsn|gtn|gs|gt|gx|gl|ccn|cc|fc|mc|g)?\b")   # v1.6.7: + gx, gl, ccn, fc
        if m:
            return "yashica electro 35" + (" " + m.group(1) if m.group(1) else "")
        if c(r"\bt\s?4\s?super\b"):
            return "yashica t4"
        if c(r"\bt\s?super\b"):
            return "yashica t super"
        m = c(r"\bt\s?([2-5])\b")
        if m:
            return "yashica t" + m.group(1)
        if c(r"\bt\s?af\b"):
            return "yashica taf"
        return None
    if c(r"\bkyocera\b"):
        if c(r"\bslim\s?t\b"):
            return "kyocera slim t"
        if c(r"\bt\s?proof\b"):
            return "kyocera t proof"
        return None
    if c(r"\bcontax\b"):
        if c(r"\btvs\s?digital\b"):   # v1.6.9: e' una digitale, non la TVS a pellicola
            return "contax tvs digital"
        m = c(r"\btvs\s?(iii|ii|3|2)?\b")
        if m:
            return "contax tvs" + ({"2": " ii", "3": " iii"}.get(m.group(1) or "", " " + m.group(1) if m.group(1) else ""))
        m = c(r"\bt\s?([23])\b")
        if m:
            return "contax t" + m.group(1)
        if c(r"\bcontax\s?t\b(?!\s?\d)"):
            return "contax t"
        return None
    if c(r"\bricoh\b"):
        m = c(r"\bgr\s?1\s?(s|v)?\b")
        if m:
            return "ricoh gr1" + (m.group(1) or "")
        if c(r"\bgr\s?10\b"):
            return "ricoh gr10"
        m = c(r"\br\s?1\s?(s)?\b")
        if m:
            return "ricoh r1" + (m.group(1) or "")
        return None
    if c(r"\bfuji\w*\b|\bfinepix\b|\bcardia\b"):
        m = c(r"\bnatura\s?(classica|black)\b")
        if m:
            return "fujifilm natura " + m.group(1)
        m = c(r"\bklasse\s?(s|w)?\b")
        if m:
            return "fujifilm klasse" + (" " + m.group(1) if m.group(1) else "")
        m = c(r"\btiara\s?(ii|2)?\b")
        if m:
            return "fujifilm tiara" + (" ii" if m.group(1) else "")
        if c(r"\bsilvi\b"):
            return "fujifilm silvi f2.8"
        m = c(r"\bf\s?(30|31)\s?(fd)?\b")
        if m and c(r"\bfinepix\b|\bfuji\w*\b"):
            return "fujifilm finepix f30" if m.group(1) == "30" else "fujifilm finepix f31fd"
        return None
    if c(r"\bnikon\b"):
        if c(r"\blite\s?touch\b|\baf\s?600\b"):
            return "nikon lite touch"
        m = c(r"\bl\s?35\s?af\s?([23])?\b")   # v1.6.9: L35AF2 e L35AF3 con chiave propria (prima: niente / "obiettivo")
        if m:
            return "nikon l35af" + (m.group(1) or "")
        if c(r"\bl\s?35\s?aw\b"):   # v1.6.9: L35AW subacquea
            return "nikon l35aw"
        if c(r"\baw\s?35\s?af\b"):
            return "nikon aw35af"
        m = c(r"\b(28|35)\s?ti\b")
        if m:
            return "nikon " + m.group(1) + "ti"
        return None
    if c(r"\bminolta\b"):
        if c(r"\bhi\s?matic\s?af\s?2\b"):
            return "minolta hi-matic af2"
        if c(r"\bprod\s?20\s?s?\b"):
            return "minolta prod 20s"
        if c(r"\btc\s?1\b"):
            return "minolta tc-1"
        return None
    if c(r"\bleica\b"):
        if c(r"\b(?:blitz|aufsteckblitz|flash|cf\s?d|gls\s?\d*|gmp\s?\d*|reflector|pole|prisma?)\b"):   # v1.6.9: accessori
            return None
        _t = t.lower()
        _mini = re.search(r"\bmini", _t)
        for _m in re.finditer(r"\b(?:case|pouch|tasche|etui|custodia|bag)\b", _t):   # v1.6.9: custodia venduta da sola
            if (_mini and _m.start() < _mini.start()) or re.match(r"\W*(?:\w+\W+)?(?:f\u00fcr|fur|fuer|for|pour|per|para)\b", _t[_m.end():]):
                return None
        if c(r"\bminilux\b"):
            return "leica minilux"
        m = c(r"\bmini\s?(ii|2|3)?\b")
        if m:
            return "leica mini" + {"ii": " ii", "2": " ii", "3": " 3"}.get(m.group(1) or "", "")
        return None
    if c(r"\bcanon\b|\bcanonet\b"):
        if c(r"\bprima\s?mini\s?(?:ii|2|ll)\b"):   # v1.6.9: la Mini II vale circa il doppio della prima
            return "canon prima mini ii"
        if c(r"\bprima\s?mini\b"):
            return "canon prima mini"
        if c(r"\bdial\s?35\b"):   # v1.6.9: Canon Dial 35 con chiave propria
            return "canon dial 35"
        if c(r"\bdemi\b(?!\s?format)"):   # v1.6.9: "demi-format" in francese = mezzo formato, non il modello
            if c(r"\bee\s?17\b"):   # v1.6.9: la Demi EE17 vale il doppio delle altre Demi
                return "canon demi ee17"
            return "canon demi"
        if c(r"\bcanonet\b|\bql\s?17\b"):
            if c(r"\bg\s?iii\b|\bgiii\b"):
                return "canon canonet ql17 giii"
            if c(r"\bql\s?17\b"):
                return "canon canonet ql17"
        return None
    if c(r"\brollei\s?35\s?(?:classic|se|te|led|af|s|t|b)?\b") and not c(r"\b[bc]\s?35\b"):
        if c(r"\b(?:prospekt|brochure|katalog|catalogo|poster|flyer)\b"):   # v1.6.9: solo carta, non la fotocamera
            return None
        m = c(r"\brollei\s?35\s?(classic|se|te|led|af|s|t|b)?\b")   # v1.6.9: anche "35S", "35T", "35SE" attaccati; 35 B a parte
        return "rollei 35" + (" " + m.group(1) if m.group(1) else "")
    if c(r"\bminox\b"):
        if c(r"\b(?:d\s?35|data\s?back|databack|datenr\w*|r\w*ckwand|anleitung|bedienungsanleitung|manuale|manual)\b"):   # v1.6.9: accessori
            return None
        m = c(r"\b35\s?(gt\s?[esx]|gt[esx]|gt|gse|gs|gl|el|ml|mb|mdc|al|pe|pl)?\b")   # v1.6.9: aggiunte GSE, GS, MB, MDC, AL, GT-S, GT-X
        _fl = re.search(r"\b(?:blitz\w*|flash|fc\s?35|mf\s?35)\b", u)
        if m and _fl and _fl.start() < m.start():   # v1.6.9: il flash venduto da solo ("Minox Blitz FC 35"), non "35 GL con flash"
            return None
        if m:
            suf = (m.group(1) or "").replace(" ", "")
            return "minox 35" + (" " + {"gte": "gt-e", "gts": "gt-s", "gtx": "gt-x"}.get(suf, suf) if suf else "")
    return None


def _fotocamera_corpo(t):
    """Chiave del solo corpo macchina se il titolo ha marca + sigla; il controllo kit lo fa chiave_codice."""
    if "canon" in t and _RE_ADATTATORE.search(t):           # v1.4.1: "Mount Adapter EF-EOS R" non e' una EOS R
        return None
    if "canon" in t:
        m = _RE_CANON.search(t)
        if m:
            mod = re.sub(r"[\s-]+", "", m.group("m"))                # v1.4.2: "r-100" -> "r100"
            return "canon eos " + mod + _mark(m.group("mk"))
        m = _RE_EOS_PELLICOLA.search(t)
        if m:
            return "canon eos " + m.group(1) + (m.group(2) or "")
        m = _RE_CANON_G.search(t)
        if m:
            return f"canon powershot g{m.group(1)}x" + _mark(m.group("mk"))
        m = _RE_IXUS.search(t)
        if m:
            return f"canon ixus {m.group(1)}" + (f" {m.group(2)}" if m.group(2) in ("hs", "is") else "")
        m = _RE_CANON_PS.search(t)
        if m:
            if m.group(1):
                return f"canon powershot g{m.group(2)}"
            return f"canon powershot {m.group(3)}{m.group(4)}" + (f" {m.group(5)}" if m.group(5) else "")
    if "nikon" in t:
        m = _RE_COOLPIX.search(t)
        if m:
            return "nikon coolpix " + re.sub(r"\s+", "", m.group(1))
        m = _RE_NIKON.search(t)
        if m:
            return "nikon " + re.sub(r"\s+", "", m.group(1)) + _gen(m.group("mk"))
    if "sony" in t or "cyber" in t:
        ts = re.sub(r"\b(?:alpha|alfa)\s*(?=\d)", "a", t)          # "alpha 7 iii" -> "a7 iii"
        m = _RE_SONY.search(ts)
        if m and ("sony" in t or m.group(1).startswith("rx")):
            return "sony " + re.sub(r"[-\s]", "", m.group(1)) + _gen(m.group("mk"))
        m = _RE_SONY_DSC.search(t)
        if m:
            return f"sony cyber-shot {m.group(1)}{m.group(2)}{m.group(3)}"
    if "ricoh" in t:
        m = _RE_RICOH_GR.search(t)
        if m:
            mod = re.sub(r"\s+", " ", m.group(1) or "").strip()
            mod = {"2": "ii", "3": "iii", "4": "iv", "3x": "iiix", "iii x": "iiix"}.get(mod, mod).replace("iii x", "iiix")
            mod = re.sub(r"digital ([2-4])", lambda x: "digital " + _romano(x.group(1)), mod)
            return "ricoh gr" + (f" {mod}" if mod else "")
    if "olympus" in t or re.search(r"\bmju\b", t):
        m = _RE_OLYMPUS.search(t)
        if m:
            mod = re.sub(r"\s+", " ", m.group(1)).strip()
            if re.match(r"tg", mod):
                mod = "tg-" + re.sub(r"\D", "", mod)
            elif re.match(r"(mju|mu)\s*-?\s*(ii|2)$", mod):
                mod = "mju ii"
            elif re.match(r"(mju|mu)\s+zoom", mod):
                mod = "mju zoom"
            elif re.match(r"pen", mod):
                mod = "pen-f"
            else:
                mm = re.match(r"e\s?-?\s?(m|pl|p)\s?(\d{1,2})(?:\s*mark\s*(iv|iii|ii|[2-4]))?", mod)
                mod = f"e-{mm.group(1)}{mm.group(2)}" + _mark(mm.group(3))
            return "olympus " + mod
    m = _RE_PELLICOLA_COMPATTE.search(t)
    if m:
        if m.group(1):
            return "yashica t" + (m.group(2) or "af")
        return "contax " + re.sub(r"\s+", " ", m.group(4))
    if "fuji" in t:
        m = _RE_FUJI.search(t)
        if m:
            mod = m.group(1)
            if "-" not in mod and mod[1] in "tehsam" and not mod.startswith("x100"):
                mod = mod[0] + "-" + mod[1:]
            return "fujifilm " + mod
        m = _RE_FUJI_COMPATTA.search(t)
        if m:
            return "fujifilm " + re.sub(r"\s+", "", m.group(1))
    if "lumix" in t:
        m = _RE_LUMIX.search(t)
        if m:
            return "panasonic lumix " + m.group(1)
    return None


# --- obiettivi ----------------------------------------------------------------
_MARCHE_OTTICHE = {
    "canon": "canon", "nikon": "nikon", "nikkor": "nikon", "sigma": "sigma", "tamron": "tamron", "sony": "sony",
    "tokina": "tokina", "pentax": "pentax", "olympus": "olympus", "samyang": "samyang", "zeiss": "zeiss",
    "fujinon": "fujifilm", "fujifilm": "fujifilm", "panasonic": "panasonic", "voigtlander": "voigtlander",
    "yongnuo": "yongnuo", "takumar": "takumar", "minolta": "minolta", "rokkor": "minolta", "helios": "helios",
    "industar": "industar", "jupiter": "jupiter", "yashica": "yashica", "yashinon": "yashica", "ttartisan": "ttartisan",
    "7artisans": "7artisans", "viltrox": "viltrox", "laowa": "laowa",
}
_MARCHE_VINTAGE = ("takumar", "minolta", "helios", "industar", "jupiter", "yashica")
_RE_HELIOS = re.compile(r"\bhelios\s*-?\s*(44|40|81|77)\s*-?\s*(m)?\s*-?\s*(\d)?(?![\d])")
_RE_ZOOM_SENZA_MM = re.compile(r"\b(\d{1,3})\s*-\s*(\d{2,3})\s+f\s*(\d(?:[.,]\d)?)(?:\s*-\s*(\d(?:[.,]\d)?))?\b")
_RE_TSTOP = re.compile(r"\bt\s*(\d(?:[.,]\d)?)\b")
# incisione sulla ghiera "1:1.4/50" oppure "50 1.4" senza "mm" (solo per le marche vintage)
_RE_INCISIONE = re.compile(r"(?<!\d)1\s?:\s?(\d(?:[.,]\d)?)\s*/?\s*(\d{2,3})(?=\s?mm\b|\b)")    # "/" diventa spazio in _norm
_RE_FOCALE_NUDA = re.compile(r"\b(\d{2,3})\s*(?:mm)?\s+f?\s*/?\s*(\d[.,]\d)\b")
_RE_FOCALE = re.compile(r"(?:\b|(?<=rf)|(?<=ef)|(?<=fe))(\d{2,3})(?:\s*-\s*(\d{2,3}))?\s*mm\b")
_ATTACCHI = ("ef-s", "ef-m", "ef", "rf-s", "rf", "af-s", "af-p", "af-d", "af", "fe", "m42", "fd", "mft", "e-mount")


def _serie_takumar(t):
    return "smc " if re.search(r"\bsmc\b", t) else ("super " if re.search(r"\bsuper\b", t) else "")


def _obiettivo_vintage(t, marca):
    m = _RE_INCISIONE.search(t)
    if m:
        apertura, focale = m.group(1).replace(",", "."), m.group(2)
    else:
        m = _RE_FOCALE_NUDA.search(t)
        if not m:
            return None
        focale, apertura = m.group(1), m.group(2).replace(",", ".")
    if not 0.95 <= float(apertura) <= 8:
        return None
    serie = _serie_takumar(t) if marca == "takumar" else ""
    attacco = next((a for a in _ATTACCHI if re.search(r"(?<![a-z0-9])" + re.escape(a) + (r"(?![a-z])" if a in ("rf", "ef") else r"(?![a-z0-9])"), t)), "")
    return f"obiettivo {serie}{marca} {focale}mm f{apertura}" + (f" {attacco}" if attacco else "")


_RE_ATTACCO_PRIMA = re.compile(r"\b(?:per|for|fur|pour|para|attacco|monture|montura|mount|innesto|baionetta|fit|"
                               r"compatibile|compatible)\s+(?:[\w-]+\s+)?$")


def _marca_ottica(t):
    """Marca del produttore: la prima nel titolo che NON e' preceduta da 'per/for/attacco...' ("Yongnuo 50mm per Nikon F"
    e' uno Yongnuo; "Sigma 70-300 per Minolta AF" e' un Sigma)."""
    trovate = []
    for k, v in _MARCHE_OTTICHE.items():
        for m in re.finditer(r"\b" + k + r"\b", t):
            trovate.append((m.start(), v))
    if not trovate:
        return None
    trovate.sort()
    if any(v == "takumar" for _, v in trovate):
        return "takumar"                                      # "Pentax Super Takumar": la serie conta piu' della marca
    for pos, v in trovate:
        if not _RE_ATTACCO_PRIMA.search(t[:pos]):
            return v
    return trovate[0][1]


def _obiettivo(t):
    marca = _marca_ottica(t)
    if not marca:
        return None
    k = _obiettivo_misure(t, marca)
    if k or marca != "helios":
        return k
    m = _RE_HELIOS.search(t)                                  # "Helios-44M-4 2/58": la sigla dice focale e apertura
    if m and m.group(1) in _HELIOS:
        attacco = "m42" if re.search(r"\bm42\b", t) else ""
        return f"obiettivo helios {_HELIOS[m.group(1)]}" + (f" {attacco}" if attacco else "")
    return None


_HELIOS = {"44": "58mm f2", "40": "85mm f1.5", "81": "50mm f2", "77": "50mm f1.8"}


def _obiettivo_misure(t, marca):
    m_f = _RE_FOCALE.search(t)
    if not m_f:
        m_z = _RE_ZOOM_SENZA_MM.search(t)                     # "XF 16-50 f/2.8-4.8" senza "mm"
        if m_z:
            ap = m_z.group(3).replace(",", ".") + (("-" + m_z.group(4).replace(",", ".")) if m_z.group(4) else "")
            attacco = next((a for a in _ATTACCHI if re.search(r"(?<![a-z0-9])" + re.escape(a) + (r"(?![a-z])" if a in ("rf", "ef") else r"(?![a-z0-9])"), t)), "")
            return f"obiettivo {marca} {m_z.group(1)}-{m_z.group(2)}mm f{ap}" + (f" {attacco}" if attacco else "")
        return _obiettivo_vintage(t, marca) if marca in _MARCHE_VINTAGE else None
    resto = t[m_f.end() - 2:]                               # parte dopo "mm"
    m_a = (re.search(r"\bf\s*/?\s*(\d(?:[.,]\d)?)(?:\s*-\s*(\d(?:[.,]\d)?))?\s*([gde])?\b", resto)
           or re.search(r"\s(\d[.,]\d)(?:\s*-\s*(\d[.,]\d))?\s*([gde])?\b", resto)      # "f/1.8", "f4" oppure "1.8"
           or re.search(r"(?<!\d)1\s?:\s?(\d(?:[.,]\d)?)(?:\s*-\s*(\d(?:[.,]\d)?))?\s*([gde])?\b", resto))  # "1:1.8D"
    if not m_a:
        m_t = _RE_TSTOP.search(resto)                        # obiettivi cine: "35mm T1.5"
        if m_t and 0.95 <= float(m_t.group(1).replace(",", ".")) <= 8:
            attacco = next((a for a in _ATTACCHI if re.search(r"(?<![a-z0-9])" + re.escape(a) + (r"(?![a-z])" if a in ("rf", "ef") else r"(?![a-z0-9])"), t)), "")
            return f"obiettivo {marca} {m_f.group(1)}mm t{m_t.group(1).replace(',', '.')}" + \
                (f" {attacco}" if attacco else "")
        return _obiettivo_vintage(t, marca) if marca in _MARCHE_VINTAGE else None   # "1:3.5/28mm"
    apertura = m_a.group(1).replace(",", ".")
    if float(apertura) < 0.95 or float(apertura) > 8:
        return None
    if m_a.group(2):
        apertura += "-" + m_a.group(2).replace(",", ".")
    suff = m_a.group(3) or ""
    focale = m_f.group(1) + (("-" + m_f.group(2)) if m_f.group(2) else "")
    attacco = next((a for a in _ATTACCHI if re.search(r"(?<![a-z0-9])" + re.escape(a) + (r"(?![a-z])" if a in ("rf", "ef") else r"(?![a-z0-9])"), t)), "")
    serie = _serie_takumar(t) if marca == "takumar" else ""
    return f"obiettivo {serie}{marca} {focale}mm f{apertura}{suff}" + (f" {attacco}" if attacco else "")


# --- tastiere e pedali --------------------------------------------------------
_RE_BOSS = re.compile(r"\bboss\b(?:\s+\w+){0,3}?\s+([a-z]{2,3})\s?-?\s?(\d{1,4})(?:-?([a-z]{1,2})|\s?-\s?([a-z]{1,2})|\s([a-z]))?(?![\w])")
_RE_ROLAND = re.compile(r"\broland\b(?:\s+\w+){0,3}?\s+(?:(jd)\s?-?\s?(xi)|(juno)\s?-?\s?(ds|di|gi|g|x)|(go)\s?:?\s?(piano)|"
                        r"([a-z]{1,5})\s?-?\s?(\d{1,4}[a-z]{0,2})(?:\s(sx|nx|gx))?)(?![\w])")
_RE_YAMAHA = re.compile(r"\byamaha\b(?:\s+\w+){0,3}?\s+(psr[-\s]?[a-z]?\d{2,4}[a-z]?|dgx-?\d{3}|p-?\d{2,3}[a-z]?|ypg-?\d{3}|"
                        r"mx\d{2}|ez-?\d{3}|np-?\d{2}[a-z]?)\b")


def _musica(t):
    if "hugo boss" not in t:
        m = _RE_BOSS.search(t)
        if m:
            suff = m.group(3) or m.group(4) or m.group(5) or ""
            return f"boss {m.group(1)}-{m.group(2)}{suff}"          # "PH 1 R" e "PH-1R" -> boss ph-1r
    m = _RE_ROLAND.search(t)
    if m:
        g = [x for x in m.groups() if x]
        return "roland " + "-".join(g[:2]) + (f"{g[2]}" if len(g) > 2 else "")
    m = _RE_YAMAHA.search(t)
    if m:
        return f"yamaha {m.group(1).replace(' ', '-')}"
    return None


# --- cuffie -------------------------------------------------------------------
_RE_SONY_CUFFIE = re.compile(r"\bsony\b(?:\s+\w+){0,2}?\s+(wh|wf)-?\s?(1000x[mx]\d|ch\d{2,3}[a-z]?|xb\d{2,3}[a-z]?|c\d{3}|"
                             r"ult\s?\d{3}n?|ls\d{3}n?)\b")
_RE_SONY_NOMI = re.compile(r"\b(ult\s?-?\s?wear|linkbuds(?:\s*(?:s|fit|open))?)\b")
_RE_BOSE_NUOVE = re.compile(r"\b(?:quiet\s?comfort|qc)\s?(ultra|se|earbuds)\b")
_RE_BOSE = re.compile(r"\bbose\b(?:\s+\w+){0,3}?\s+(?:(?:quiet\s?comfort|qc)\s?(\d{2})\s*(ii|2)?|(nc\s?700|700))\b")
_RE_SENNHEISER = re.compile(r"\bsennheiser\b(?:\s+\w+){0,2}?\s+(hd\s?\d\.\d{2}\s?[a-z]{0,5}|hd\s?\d{2,3}[a-z]{0,2}|ie\s?\d{2,3}[a-z]{0,2}|"
                            r"momentum\s*\d?(?:\s*true wireless)?)\b")
_RE_BEYER = re.compile(r"\bbeyerdynamic\b(?:\s+\w+){0,2}?\s+(dt\s?-?\s?\d{3,4}[a-z]{0,2})(?:\s+(pro))?(?:.*?\b(\d{2,3})\s*ohm)?")


def _cuffie(t):
    m = _RE_SONY_CUFFIE.search(t)
    if m:
        return f"sony {m.group(1)}-" + re.sub(r"\s+", "", m.group(2))
    if "sony" in t:
        m = _RE_SONY_NOMI.search(t)
        if m:
            return "sony " + re.sub(r"[\s-]+", " ", m.group(1)).replace("ult wear", "ult wear").strip()
    m = _RE_BOSE_NUOVE.search(t)
    if m and ("bose" in t or "quietcomfort" in t or "quiet comfort" in t):
        tipo = m.group(1)
        buds = tipo == "earbuds" or bool(re.search(r"\b(earbuds|buds|ecouteurs|auriculares|in-ear)\b", t))
        gen2 = bool(re.search(r"\b(?:gen\w*\s*2|2\s*(?:a|e|nd|eme|°)?\s*gen\w*|2nd)\b", t))
        base = "bose qc earbuds" if tipo == "earbuds" else f"bose qc {tipo}" + (" earbuds" if buds else "")
        return base + (" 2" if gen2 else "")
    m = _RE_BOSE.search(t)
    if m:
        if m.group(3):
            return "bose nc700"
        return f"bose qc{m.group(1)}" + (" ii" if m.group(2) else "")
    m = _RE_SENNHEISER.search(t)
    if m:
        return "sennheiser " + re.sub(r"\s+", "", m.group(1)) if not m.group(1).startswith("momentum") else \
            "sennheiser " + re.sub(r"\s+", " ", m.group(1)).strip()
    m = _RE_BEYER.search(t)
    if m:
        return "beyerdynamic " + re.sub(r"[\s-]+", "", m.group(1)) + (" pro" if m.group(2) else "") + \
            (f" {m.group(3)}ohm" if m.group(3) else "")
    return None


# --- action cam e droni -------------------------------------------------------
_RE_GOPRO = re.compile(r"\bgopro\b(?:\s+\w+){0,2}?\s*hero\s*-?\s*(\d{1,2})(?:\s*(black|silver|white|session))?")
_RE_GOPRO2 = re.compile(r"\bgopro\b(?:\s+\w+){0,2}?\s*hero\s*(black|silver|white|session)\s*(\d{1,2})?")
_RE_DJI = re.compile(
    r"\bdji\b(?:\s+\w+){0,2}?\s*(mic\s*(?:mini\s*[2-4]?|[2-4])?|mavic\s*(?:mini\s*[23]?|air\s*2s?|2\s*(?:pro|zoom)|3|pro)|"
    r"mini\s*(?:se|2|3|4)(?:\s*pro)?|air\s*(?:2s?|3)|osmo\s*(?:action\s*[2345]?|pocket\s*(?:[1-4]\s?p(?![a-z0-9])|[1-4])?|mobile\s*\d|360)|"
    r"tello|spark|phantom\s*\d(?:\s*pro)?|avata|"
    r"neo\s?-?\s?2(?![0-9])(?!\s*(?:x\b|batt|akku|bater|pz|pezzi|eliche|propell))|neo)\b")   # v1.4.2: Neo 2 a parte


_RE_DJI_ACTION = re.compile(r"\bdji\b(?:\s+\w+){0,2}?\s*(?:osmo\s*)?action\s*([2-6])\s*-?\s*(pro)?\b")
_RE_DJI_RS = re.compile(r"\bdji\b(?:\s+\w+){0,1}?\s*(?:ronin\s*)?(rs\s*[2-4](?:\s*(?:mini|pro))?|rsc\s*2)\b")


def _actioncam(t):
    m = _RE_DJI_ACTION.search(t)
    if m:
        return f"dji osmo action {m.group(1)}" + (" pro" if m.group(2) else "")
    m = _RE_DJI_RS.search(t)
    if m:
        return "dji " + re.sub(r"\s+", " ", m.group(1)).strip()
    m = _RE_GOPRO.search(t)
    if m:
        return f"gopro hero{m.group(1)}" + (f" {m.group(2)}" if m.group(2) else "")
    m = _RE_GOPRO2.search(t)
    if m and m.group(2):
        return f"gopro hero{m.group(2)} {m.group(1)}"
    m = _RE_DJI.search(t)
    if m:
        k = "dji " + re.sub(r"(\d) p$", r"\1p", re.sub(r"\s+", " ", m.group(1)).strip())
        return re.sub(r"^dji neo\s?-?\s?2$", "dji neo 2", k)          # v1.4.2: "neo2", "neo-2" -> "dji neo 2"
    return None


# --- casa ---------------------------------------------------------------------
_RE_DYSON = re.compile(r"\bdyson\b(?:\s+\w+){0,2}?\s*(v\s?(?:[5-9]|1[0-9])|sv\s?\d{2}|dc\s?\d{2}|airwrap|supersonic|"
                       r"corrale|hp0\d|am\d{2})\b(?:\s+(absolute|animal|motorhead|slim|detect|fluffy|origin))?")
_RE_BIMBY = re.compile(r"\b(?:bimby|thermomix|vorwerk)\b(?:\s+\w+){0,2}?\s*(tm\s?(?:31|5|6|7)|friend)\b")
_RE_ROOMBA = re.compile(r"\broomba\b(?:\s+\w+){0,2}?\s*([ijse]\d{1,2}\+?|\d{3})(?![a-z0-9])")
_RE_FOLLETTO = re.compile(r"\b(?:folletto|kobold|vorwerk)\b(?:\s+\w+){0,2}?\s*(vk\s?\d{3})\b")


def _casa(t):
    m = _RE_DYSON.search(t)
    if m:
        return "dyson " + re.sub(r"\s+", "", m.group(1)) + (f" {m.group(2)}" if m.group(2) else "")
    m = _RE_BIMBY.search(t)
    if m:
        return "bimby " + re.sub(r"\s+", "", m.group(1))
    m = _RE_ROOMBA.search(t)
    if m:
        return "roomba " + m.group(1)
    m = _RE_FOLLETTO.search(t)
    if m:
        return "folletto " + re.sub(r"\s+", "", m.group(1))
    return None


# --- orologi ------------------------------------------------------------------
_RE_GSHOCK = re.compile(r"\bg[- ]?shock\b(?:\s+\w+){0,2}?\s*([a-z]{1,3}-?\d{3,5}[a-z0-9]{0,4})\b")
_RE_CASIO_W = re.compile(r"\bcasio\b(?:\s+\w+){0,3}?\s+(f-?91w|a\d{3}w?|ae-?\d{4}|mtp-?\d{3,4}|ltp-?\d{3,4}|efr-?\d{3,4}|"
                         r"efv-?\d{3,4}|eqb-?\d{3,4}|ecb-?\d{3,4}|efs-?s?\d{3,4}|efb-?\d{3,4}|mdv-?\d{3}|w-?\d{2,3})\b")
_RE_SEIKO = re.compile(r"\bseiko\b(?:\s+\w+){0,5}?\s+(skx\s?\d{3}[a-z]?|snk\d{3}[a-z]?|srpd?\d{2,3}[a-z]?|srp[a-z]\d{2}[a-z0-9]{0,2}|"
                       r"sarb\d{3}|snxs\d{2}|sbdc\d{3}|ssc\d{3})\b")


_RE_CASIO_VINTAGE = re.compile(r"\b(a\d{3}w|abl-?\d{3}[a-z]{0,2}|la-?\d{3}w)\w*")


def _orologi(t):
    m = _RE_GSHOCK.search(t)
    if m:
        return "casio g-shock " + m.group(1).replace("-", "")
    m = _RE_CASIO_W.search(t)
    if m:
        return "casio " + m.group(1).replace("-", "")
    if "casio" in t:
        m = _RE_CASIO_VINTAGE.search(t)                       # "A168WA reloj digital Casio": sigla prima della marca
        if m:
            return "casio " + m.group(1).replace("-", "")
    m = _RE_SEIKO.search(t)
    if m:
        return "seiko " + m.group(1).replace(" ", "")
    return None


# --- console ------------------------------------------------------------------
_CONSOLE = [
    (r"\b(?:playstation|ps)\s?(1|2|3|4|5)\b(?:\s+(super slim|slim|fat|pro|digital edition|digital))?", "playstation"),
    (r"\bpsp\s?(1000|2000|3000|e1000|go|street)?\b", "psp"),
    (r"\b(?:ps\s?vita|playstation vita)\s?(1000|2000)?\b", "ps vita"),
    (r"\b(?:nintendo\s)?(new 3ds xl|new 3ds|3ds xl|3ds|2ds xl|2ds|dsi xl|dsi|ds lite)\b|\bnintendo\s(ds)\b", "nintendo"),
    (r"\bnintendo\s+switch(?:\s+(lite|oled|2))?\b", "nintendo switch"),               # 'switch' da solo puo' essere uno switch di rete
    (r"\b(?:nintendo\s)?(wii u|wii|gamecube|n64|nintendo 64|snes|super nintendo|nes)\b", "nintendo"),
    (r"\bgame\s?boy\s+(advance sp|advance|color|pocket|classic|micro)\b", "game boy"),
    (r"\bxbox\s+(360(?:\s+(?:slim|e|s))?|one(?:\s+(?:s|x))?|series\s+[sx])\b", "xbox"),
    (r"\b(mega\s?drive|dreamcast|master system)\b", "sega"),
]


_RE_PREFISSO_CONSOLE = re.compile(r"^(?:(?:console|consolle|sony|microsoft|nintendo|usata|usato|originale|vendo)\s+)+")


_RE_GIOCO = re.compile(
    r"\b(giochi|gioco|games|videogiochi|videogioco|bundle|controller|joypad|joystick|cartuccia|cartucce|spiel|spiele|"
    r"juego|juegos|jeu|jeux|jogo|jogos|videojuego|cartouche|kamera|camera|spel|spellen|spil|spill|gra|hra|"
    r"game(?!\s?(?:boy|cube|gear))|"
    # titoli/serie di giochi (un titolo "Nintendo Switch Sports" e' un gioco, non la console)
    r"mario|zelda|pokemon|fifa|pes|kart|smash|sports?|minecraft|lego|sonic|gta|grand theft|call of duty|assassin\w*|"
    r"spider-?man|crash|spyro|animal crossing|kirby|metroid|donkey kong|xenoblade|splatoon|luigi|yoshi|ring ?fit|"
    r"just dance|bioshock|snoopy|nightmares?|dino|god of war|horizon|uncharted|gran turismo|tekken|resident evil|"
    r"final fantasy|star wars|harry potter|naruto|dragon ball|ratchet|halo|forza|need for speed|nfs|"
    r"titeuf|medievil|daxter|jak|tomb raider|batman|cars|frozen|barbie|paw patrol|peppa)\b")
_RE_DOPO_CONSOLE_GIOCO = re.compile(r"^\s*(?::|\s-\s|\s–\s)\s*(?!console|consolle|lite|oled|slim|nera|nero|bianca|bianco|"
                                    r"blu|rossa|neon|grigia|grigio|usata|usato|originale|perfett|come nuov|nuov|promo|"
                                    r"offerta|completa|completo|funzionante|ottim|pal|ita|jp|usa|modell|model|v\d|version|ue\b|eu\b|\d)[a-z]")
_RE_CONSOLE_DE_JEUX = re.compile(r"\b(?:console|consola|consolle) de (?:jeux|juegos|jeu)(?: video\w*)?\b|\bspielkonsole\b")


def _console(t):
    t = _RE_CONSOLE_DE_JEUX.sub("console", t)
    if _RE_GIOCO.search(t):
        return None                                           # gioco, console con giochi o accessori: prezzo non confrontabile
    pre = _RE_PREFISSO_CONSOLE.match(t)
    n_pre = pre.end() if pre else 0
    ha_console = re.search(r"\bconsol+e?\b", t) is not None
    for rx, prefisso in _CONSOLE:
        m = re.search(rx, t)
        if not m:
            continue
        # "FIFA 23 PS4", "Mario Kart Nintendo Switch" sono GIOCHI: la console deve aprire il titolo o dirsi "console"
        if not ha_console and m.start() > n_pre + 2:
            continue
        if not ha_console and _RE_DOPO_CONSOLE_GIOCO.match(t[m.end():]):
            continue                                          # "Nintendo Switch: Little Nightmares" e' un gioco
        g = [x for x in m.groups() if x]
        if prefisso == "playstation":
            return "playstation " + " ".join(g)
        if prefisso == "nintendo switch":
            return "nintendo switch" + (f" {g[0]}" if g else "")
        if prefisso == "sega":
            return "sega " + g[0].replace(" ", "")
        if not g:
            return prefisso
        return f"{prefisso} {g[0]}" if prefisso not in ("nintendo", "game boy", "xbox") else f"{prefisso} {g[0]}"
    return None


# --- calcolatrici -------------------------------------------------------------
_RE_HP = re.compile(r"\b(?:hp|hewlett packard)\b(?:\s+\w+){0,2}?\s*-?\s*(11c|12c|15c|16c|10bii\+?|17bii\+?|19bii|35s|42s|"
                    r"48g[x+]?|48s[x]?|49g\+?|50g|41c[vx]?|28[cs]|32sii?|33s|30b|prime|[23]\d[ce])\b")
_RE_HP_RIEDIZIONE = re.compile(r"\b(collector\w*|limited|le|ce|anniversary|30th|edizione limitata|edition)\b")
_RE_TI = re.compile(r"\b(?:texas instruments|texas|ti)[- ]?(?:\s*)(83(?:\s*plus)?(?:\s*ce)?|84(?:\s*plus)?(?:\s*ce)?|89"
                    r"(?:\s*titanium)?|30x(?:\s*ii[bs])?|36x(?:\s*pro)?|92(?:\s*plus)?|nspire(?:\s*cx)?(?:\s*cas)?(?:\s*ii)?|"
                    r"8[0-6](?:\s*(?:stats?|plus))?|66|95|voyage\s*200)\b")
_RE_TI_CX2 = re.compile(r"\b(?:texas instruments|texas|ti)\b.*?\b(?:nspire\s*)?cx\s*-?\s*ii\b")
_RE_CASIO_C = re.compile(r"\bcasio\b(?:\s+\w+){0,2}?\s+(fx-?\d{3,4}[a-z]{0,6}|fx-?cg\d{2}|classpad\s?\d*)\b")


def _calcolatrici(t):
    t = re.sub(r"\bhp(?=\d)", "hp ", t)                    # "HP12c" -> "hp 12c"
    m = _RE_CASIO_C.search(t)
    if m:
        return "casio " + re.sub(r"\s+", "", m.group(1))
    m = _RE_HP.search(t)
    if m:
        mod = m.group(1)
        if mod in ("15c", "12c", "16c", "11c") and _RE_HP_RIEDIZIONE.search(t):
            return f"hp {mod} le"                             # riedizione (Limited/Collector's Edition): vale molto meno
        if mod == "12c" and "platinum" in t:
            return "hp 12c platinum"
        return "hp " + mod
    if _RE_TI_CX2.search(t):                                  # CX II e CX II-T sono lo stesso modello; il CAS vale di piu'
        cas = re.search(r"\bcas\b", t) and not re.search(r"\b(?:senza|sans|sin|ohne|without|no)\s+cas\b", t)
        return "ti-nspire cx ii" + (" cas" if cas else "")
    m = _RE_TI.search(t)
    if m:
        return "ti-" + re.sub(r"\s+", " ", m.group(1)).strip()
    return None

# --- v1.3: nicchie candidate ---------------------------------------------------
_RE_MZ = re.compile(r"\bmz\s?-?\s?([a-z]{1,2}\d{1,3}[a-z]{0,2})\b")
_RE_WM = re.compile(r"\bwm\s?-?\s?([a-z]{0,3})\s?(\d{1,4}[a-z]{0,3})\b")
_RE_DISCMAN = re.compile(r"\bd\s?-\s?((?:ej|ne|e|nf|cj|sj)?\d{2,4}[a-z]{0,2})\b")


def _minidisc(t):
    if not re.search(r"\b(sony|minidisc|mini disc|md|walkman|hi-?md|net-?md)\b", t):
        return None
    m = _RE_MZ.search(t)
    return f"sony mz-{m.group(1)}" if m else None


def _walkman(t):
    if not re.search(r"\b(sony|walkman|discman)\b", t):
        return None
    m = _RE_WM.search(t)
    if m:
        return f"sony wm-{m.group(1)}{m.group(2)}"
    if re.search(r"\b(discman|cd walkman|lettore cd|cd player|cd-player)\b", t):
        m = _RE_DISCMAN.search(t)
        if m:
            return f"sony d-{m.group(1)}"
    return None


_RE_ZOOM = re.compile(r"\bzoom\b(?:\s+\w+){0,2}?\s+(h[1-8]n?|f[1-8]|r[48]|q[248]n?|podtrak\s?p\d)(?:\s*(pro|essential|xlr))?"
                      r"(?![\w.,-]|\s?mm)")
_RE_TASCAM = re.compile(r"\btascam\b(?:\s+\w+){0,2}?\s+(dr\s?-?\s?\d{2,3}[a-z]{0,3}|dp\s?-?\s?\d{3}[a-z]{0,2}|"
                        r"us\s?-?\s?\d{2,4}(?:x\d{1,2})?)(?:\s*(mk\s?ii|mkii|mk2|mk3))?\b")


def _registratori(t):
    m = _RE_ZOOM.search(t)
    if m and not _RE_LENTE.search(t):
        return "zoom " + m.group(1).replace(" ", "") + (f" {m.group(2)}" if m.group(2) else "")
    m = _RE_TASCAM.search(t)
    if m:
        mod = re.sub(r"\s|-", "", m.group(1))
        mod = re.sub(r"^([a-z]+)", r"\1-", mod)
        mk = re.sub(r"\s", "", m.group(2) or "").replace("mkii", "mk2")
        return f"tascam {mod}" + (f" {mk}" if mk else "")
    return None


_RE_FLUKE = re.compile(r"\bfluke\b(?:\s+\w+){0,3}?\s+(\d{2,4}[a-z]{0,3}|t\s?-?\s?\d{1,3}(?:\s?-\s?\d{3,4})?(?:\s*pro)?)"
                       r"(?:\s*-?\s*(v|iii|ii|iv)\b)?")


def _fluke(t):
    if "joanne fluke" in t:                                   # scrittrice di gialli
        return None
    m = _RE_FLUKE.search(t)
    if not m:
        return None
    mod = re.sub(r"\s+", "", m.group(1)).replace("pro", " pro")
    return f"fluke {mod}" + (f" {m.group(2)}" if m.group(2) else "")


_RE_ICF = re.compile(r"\bicf\s?-?\s?((?:sw|c|ds|m)?\s?\d{1,4}[a-z]{0,3})\b")
_RE_GRUNDIG = re.compile(r"\bgrundig\b(?:\s+\w+){0,2}?\s+satellit\s*(\d{3,4}|\d{1,2}|elite|750|800)\b")
_RE_TECSUN = re.compile(r"\btecsun\b(?:\s+\w+){0,2}?\s+((?:pl|s|h)\s?-?\s?\d{3,4}[a-z]{0,2})\b")


def _radio(t):
    m = _RE_ICF.search(t)
    if m and re.search(r"\b(sony|icf)\b", t):
        return f"sony icf-{m.group(1).replace(' ', '')}"
    m = _RE_GRUNDIG.search(t)
    if m:
        return f"grundig satellit {m.group(1)}"
    m = _RE_TECSUN.search(t)
    if m:
        return "tecsun " + re.sub(r"\s|-", "", m.group(1))
    return None


_RE_WACOM = re.compile(r"\b(pth|ctl|cth|ptk|ctc)\s?-?\s?(\d{3,4})(?:\s?-?\s?([a-z]{1,2}))?\b")
_RE_INTUOS_PRO = re.compile(r"\bintuos\s?pro\b(?:\s+\w+){0,1}?[\s-]+(small|medium|large|s|m|l)\b")
_RE_INTUOS = re.compile(r"\bintuos\b(?!\s?pro)(?:\s+(?:bluetooth|bt|nera|nero|black|negra|wireless))?[\s-]+(small|medium|s|m)\b")


def _tavolette(t):
    if "wacom" not in t and "intuos" not in t:
        return None
    if re.search(r"\b(cintiq|dtk|dth|dtc|mobilestudio)\b", t):
        return None                                           # display pesanti: fuori nicchia
    m = _RE_WACOM.search(t)
    if m:
        return f"wacom {m.group(1)}-{m.group(2)}"
    m = _RE_INTUOS_PRO.search(t)
    if m:
        taglia = {"s": "small", "m": "medium", "l": "large"}.get(m.group(1), m.group(1))
        return f"wacom intuos pro {taglia}"
    m = _RE_INTUOS.search(t)
    if m:
        return "wacom intuos " + {"s": "small", "m": "medium"}.get(m.group(1), m.group(1))
    return None


_RE_HHKB = re.compile(r"\b(?:hhkb|happy hacking(?: keyboard)?)\b(?:\s+\w+){0,2}?\s*(professional\s*(?:2|hybrid(?:\s*type-?s)?|classic|"
                      r"jp)|pro\s*2|hybrid(?:\s*type-?s)?|lite\s*2|studio)\b")
_RE_REALFORCE = re.compile(r"\brealforce\b(?:\s+\w+){0,2}?\s*(r[23][a-z]{0,2}|87u|104u|108u|86u|91udk|23u[a-z]?|gx1)\b")
_RE_FILCO = re.compile(r"\bfilco\b(?:\s+\w+){0,2}?\s*(majestouch\s*(?:2|3|convertible\s*[23]|minila)?)")


def _tastiere_pc(t):
    layout = " jp" if re.search(r"\b(jp|japan\w*|giappones\w*|japanese)\b", t) else ""
    m = _RE_HHKB.search(t)
    if m:
        return "hhkb " + re.sub(r"\s+", " ", m.group(1)).replace(" jp", "") + layout
    m = _RE_REALFORCE.search(t)
    if m:
        return "realforce " + m.group(1) + layout
    m = _RE_FILCO.search(t)
    if m:
        return "filco " + re.sub(r"\s+", " ", m.group(1)).strip() + layout
    return None


# --- v1.5.0: nicchie in osservazione ------------------------------------------
_RE_DISTO = re.compile(r"\bdisto\b\s*-?\s*(d\s?\d{1,3}[a-z]?|x\s?[3-6]|e\s?7\d{3}\s?i?|s\s?910|a\s?[2-8])(?![a-z0-9])")
_RE_BOSCH_LASER = re.compile(r"\b(glm|gll|gcl|grl|plr)\s*-?\s*(\d{1,3})(?:\s*-\s*(\d{1,3}))?\s*(cg|c|g|h)?(?![a-z0-9])")
_RE_FLIR = re.compile(r"\bflir\b(?:\s+\w+){0,2}?\s+(c\s?[2-5](?:\s?-?\s?x)?|e\s?\d{1,2}(?:\s?xt)?|one(?:\s*(?:pro|edge))?(?:\s*lt)?|"
                      r"tg\s?\d{3})(?![a-z0-9])")


def _misure(t):
    """Leica Disto, Bosch GLM/GLL/GCL/GRL/PLR, termocamere FLIR."""
    m = _RE_DISTO.search(t)
    if m:
        return "leica disto " + re.sub(r"\s+", "", m.group(1))
    if "bosch" in t or re.search(r"\b(glm|gll|gcl)\b", t):
        m = _RE_BOSCH_LASER.search(t)
        if m and (m.group(1) != "plr" or "bosch" in t):
            return f"bosch {m.group(1)} {m.group(2)}" + (f"-{m.group(3)}" if m.group(3) else "") + \
                (f" {m.group(4)}" if m.group(4) else "")
    m = _RE_FLIR.search(t)
    if m:
        mod = re.sub(r"\s+", " ", m.group(1)).strip()
        return "flir " + (mod if mod.startswith("one") else re.sub(r"[\s-]+", "", mod))
    return None


_RE_COROS = re.compile(r"\bcoros\b(?:\s+\w+){0,2}?\s+(pace\s*(?:pro|[234])?|apex\s*(?:2\s*pro|4[26]|2|pro)?|vertix\s*(?:2s|2)?|"
                       r"dura|nomad)(?![a-z0-9])")
_RE_WAHOO = re.compile(r"\b(?:wahoo\b(?:\s+\w+){0,1}?\s+(?:elemnt\s*)?|elemnt\s+)(bolt|roam|rival|ace)\s*(v?[23])?(?![a-z0-9])")


def _sport_altri(t):
    """Coros (orologi e Dura) e ciclocomputer Wahoo ELEMNT."""
    m = _RE_COROS.search(t)
    if m:
        return "coros " + re.sub(r"\s+", " ", m.group(1)).strip()
    m = _RE_WAHOO.search(t)
    if m:
        return f"wahoo elemnt {m.group(1)}" + (" " + m.group(2).replace("v", "") if m.group(2) else "")
    return None


_RE_INREACH = re.compile(r"\binreach\b\s*(mini\s*2|mini|messenger(?:\s*plus)?|explorer\s*\+?|se\s*\+?)?")


def _gps_outdoor(t):
    """Garmin inReach (eTrex, GPSMAP, Oregon, Montana li riconosce gia' _gps)."""
    m = _RE_INREACH.search(t)
    if m and m.group(1):
        mod = re.sub(r"\s+", " ", m.group(1)).replace(" +", "+").strip()
        return "garmin inreach " + mod.replace("explorer+", "explorer plus").replace("explorer", "explorer").replace("se+", "se plus")
    return None


_RE_AKG = re.compile(r"\bakg\b(?:\s+\w+){0,2}?\s+(k\s?-?\s?\d{2,3}[a-z]{0,3})(?:\s*(mk\s?ii|mk\s?2))?(?![a-z0-9])")


def _cuffie_hifi(t):
    """AKG K (Sennheiser e Beyerdynamic restano nella famiglia cuffie)."""
    m = _RE_AKG.search(t)
    if m:
        return "akg " + re.sub(r"[\s-]+", "", m.group(1)) + (" mk2" if m.group(2) else "")
    return None


_RE_GEN = re.compile(r"\b(\d{1,2})\s*(?:a|o|e|°|th|st|nd|rd|eme|te|ste)?\s*(?:gen\w*|generation\w*|generazione|generacion)\b|"
                     r"\bgen\w*\.?\s*(\d{1,2})\b")
_RE_KOBO = re.compile(r"\bkobo\b(?:\s+\w+){0,2}?\s+(clara\s*(?:hd|2e|bw|colou?r)?|libra\s*(?:h2o|2|colou?r)?|sage|"
                      r"elipsa\s*(?:2e)?|aura\s*(?:one|h2o|hd)?|forma|nia|glo\s*(?:hd)?)(?![a-z0-9])")


def _ereader(t):
    """Kindle Paperwhite/Oasis (solo con generazione scritta), Scribe, Colorsoft; Kobo."""
    if "kindle" in t:
        for nome in ("scribe", "colorsoft"):
            if re.search(r"\b" + nome + r"\b", t):
                return "kindle " + nome
        for linea in ("paperwhite", "oasis"):
            if linea in t:
                if linea == "paperwhite" and "signature" in t:
                    return "kindle paperwhite signature"
                g = _RE_GEN.search(t)
                if g:
                    return f"kindle {linea} {g.group(1) or g.group(2)}a gen"
                m = re.search(linea + r"\s*([1-6])(?![a-z0-9])(?![.,]\d)", t)   # v1.6.2: non "6.8 pollici"
                if m:
                    return f"kindle {linea} {m.group(1)}"
                # v1.6.2: "paperwhite 11", "oasis 10" = numero di generazione scritto senza "gen" (mai capacita' o pollici)
                gen_ok = ("7", "10", "11", "12") if linea == "paperwhite" else ("8", "9", "10")
                m = re.search(linea + r"\s*(\d{1,2})(?![a-z0-9])(?![.,]\d)(?!\s*(?:gb|go|giga|pollici|inch|\"|''))", t)
                if m and m.group(1) in gen_ok:
                    return f"kindle {linea} {m.group(1)}a gen"
                return None
        return None
    m = _RE_KOBO.search(t)
    if m:
        return "kobo " + re.sub(r"\s+", " ", m.group(1)).replace("colour", "color").strip()
    return None


_RE_CAPACITA = re.compile(r"\b(\d{2,3}|1|2)\s*(?:gb|go|giga|tb|to)\b")


def _ipod(t):
    """iPod Classic per capacita' (80/120/160 GB), iPod Video (30/60/80 GB), Nano per generazione, modificati a parte."""
    if "ipod" not in t:
        return None
    if re.search(r"\b(classic|video)\b", t):
        if re.search(r"\b(iflash|ssd|modd\w*|modific\w*|modifi\w*|sd\s*card|scheda sd)\b", t):
            return "ipod classic modificato"
        c = _RE_CAPACITA.search(t)
        cap = c.group(1) if c else ""
        if cap in ("128", "256", "512", "1", "2"):
            return "ipod classic modificato"
        if "classic" in t and cap in ("80", "120", "160"):
            return f"ipod classic {cap}gb"
        if cap in ("30", "60", "80"):
            return f"ipod video {cap}gb"
        return None
    if "nano" in t:
        g = _RE_GEN.search(t)
        if g:
            return f"ipod nano {g.group(1) or g.group(2)}a gen"
    return None


# v1.4.3: modelli che le regole generali scambiano per altro (stesse regole del monitor v56)
_RE_ALTRE_MARCHE_OTTICHE = re.compile(r"\b(?:tokina|vivitar|exakta|sigma|tamron|soligor|hanimex|cosina|kenko|samyang|"
                                      r"walimex|porst|revuenon|makinon|osawa|sunagor|vemar|beroflex)\b")


def _casi_speciali(t):
    """TCL-X100 (non e' una X100), mju II Zoom 80 (non e' una mju II), Canon FD 70-210 anche senza apertura."""
    u = re.sub(r"[^a-z0-9]+", " ", t).strip()
    if re.search(r"\btcl\s?x\s?100", u):
        return "obiettivo", "fujifilm tcl-x100" + (" ii" if re.search(r"\btcl\s?x\s?100\s?(?:ii|2)\b", u) else "")
    if re.search(r"\b(?:(?:mju|mu)\s?(?:ii|2)|stylus\s?epic)\s?zoom\s?80\b", u):
        return "fotocamera", "olympus mju ii zoom 80"
    if (re.search(r"\bcanon\b", u) and re.search(r"\bfd\b", u) and re.search(r"\b70\s?210(?:\s?mm)?\b", u)
            and not _RE_ALTRE_MARCHE_OTTICHE.search(u)):
        return "obiettivo", "obiettivo canon 70-210mm f4 fd"
    return None


def chiave_codice(titolo):
    """(famiglia, chiave) se il titolo contiene marca + sigla riconoscibili e non e' lotto/kit/ricambio/accessorio.
    Altrimenti None."""
    t = _RE_SENZA.sub(" ", _norm(titolo)).strip()
    t = re.sub(r"\bplay\s+station\b", "playstation", t)
    if not t or any(x in t for x in ESCLUDI) or _RE_ESCLUDI_PAROLE.search(t) or _e_accessorio(t):
        return None
    k = _casi_speciali(t)                                     # v1.4.3
    if k:
        return k
    k = _obiettivo(t)
    if _RE_PER_MARCA.search(t) and not k:                     # "per Garmin" = compatibile; "per Canon" su un obiettivo = attacco
        return None
    pell = _compatte_pellicola(t)                             # v1.6.0: prima del controllo kit ("35mm", "zoom")
    if pell:
        return "fotocamera", pell
    corpo = _fotocamera_corpo(t)
    if corpo:                                                 # corpo macchina: ma non kit ne' corpo + ottica
        if _RE_LENTE.search(t) or any(k in t for k in KIT_PAROLE):
            return None
        return "fotocamera", corpo
    if k:
        return "obiettivo", k
    for famiglia, fn in (("calcolatrici", _calcolatrici), ("orologi", _orologi), ("gps-bici", _gps),
                         ("smartwatch", _smartwatch), ("minidisc", _minidisc), ("walkman", _walkman),
                         ("registratori", _registratori), ("fluke", _fluke), ("radio", _radio),
                         ("tavolette", _tavolette), ("tastiere-pc", _tastiere_pc),
                         ("misure", _misure), ("sport-altri", _sport_altri), ("gps-outdoor", _gps_outdoor),
                         ("cuffie-hifi", _cuffie_hifi), ("ereader", _ereader), ("ipod", _ipod),
                         ("cuffie", _cuffie), ("action-cam-droni", _actioncam), ("casa", _casa),
                         ("console", _console), ("tastiere-pedali", _musica)):
        k = fn(t)
        if k:
            if famiglia == "smartwatch" and k.startswith("garmin edge"):
                famiglia = "gps-bici"                         # ciclocomputer: nicchia a parte (v1.3)
            return famiglia, k
    return None


# ------------------------------------------------------------------------------
# Stato: dati/annunci.txt
# campi: id|piatt|famiglia|chiave|first|last|p_first|p_last|stato|gone|ctrl|prova|url|titolo
# ctrl = ultima volta che la pagina e' risultata ONLINE o USCITA; prova = ultimo tentativo di controllo
# stato: A attivo | V uscito (rimosso/venduto) | S scaduto (non piu' visto, non controllabile)
# ------------------------------------------------------------------------------
def _p(s):
    return str(s).replace("|", "/").replace("\n", " ").replace("\r", " ").strip()


class Annuncio:
    __slots__ = ("id", "piatt", "famiglia", "chiave", "first", "last", "p_first", "p_last", "stato", "gone",
                 "ctrl", "prova", "url", "titolo")

    def __init__(self, id, piatt, famiglia, chiave, first, last, p_first, p_last, stato="A", gone=0.0, ctrl=0.0,
                 prova=0.0, url="", titolo=""):
        self.id, self.piatt, self.famiglia, self.chiave = id, piatt, famiglia, chiave
        self.first, self.last, self.p_first, self.p_last = float(first), float(last), float(p_first), float(p_last)
        self.stato, self.gone, self.ctrl, self.url, self.titolo = stato, float(gone), float(ctrl), url, titolo
        self.prova = float(prova)

    def riga(self):
        return "|".join([_p(self.id), _p(self.piatt), _p(self.famiglia), _p(self.chiave), f"{self.first:.0f}",
                         f"{self.last:.0f}", f"{self.p_first:.2f}", f"{self.p_last:.2f}", self.stato,
                         f"{self.gone:.0f}", f"{self.ctrl:.0f}", f"{self.prova:.0f}", _p(self.url),
                         _p(self.titolo)[:70]])

    @staticmethod
    def da_riga(riga):
        p = riga.rstrip("\n").split("|", 13)
        if len(p) < 14:
            return None
        try:
            return Annuncio(p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7], p[8], p[9], p[10], p[11], p[12], p[13])
        except ValueError:
            return None


def carica_annunci(path=None):
    path = path or FILE_ANNUNCI
    out = {}
    if os.path.exists(path):
        with open(path, encoding="utf-8") as f:
            for riga in f:
                a = Annuncio.da_riga(riga)
                if a:
                    out[a.id] = a
    return out


def salva_annunci(annunci, now, path=None):
    path = path or FILE_ANNUNCI
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    tieni = []
    for a in annunci.values():
        if a.stato == "V" and now - a.gone > GIORNI_CONSERVA_USCITI * 86400:
            continue
        if a.stato == "S" and now - a.last > (GIORNI_CONSERVA_SCADUTI + 45) * 86400:
            continue
        tieni.append(a)
    # v1.4.2: i venduti ("V") restano SEMPRE (fino a GIORNI_CONSERVA_USCITI): sono il dato piu' prezioso e, non
    # comparendo piu' nelle ricerche, erano proprio i primi a essere tagliati. Il resto: i visti piu' di recente.
    usciti = [a for a in tieni if a.stato == "V"]
    altri = sorted((a for a in tieni if a.stato != "V"), key=lambda a: a.last)
    posti = max(0, MAX_RIGHE_ANNUNCI - len(usciti))
    # v1.4.4: con meno annunci del tetto, altri[len(altri) - posti:] partiva da un indice NEGATIVO e teneva solo
    # gli ultimi pochi (18/12 01:44: da 20000 a 830 righe). Ora si tagliano solo i piu' vecchi, e solo se servono.
    tieni = usciti + altri[max(0, len(altri) - posti):]
    tieni.sort(key=lambda a: (a.first, a.id))                 # ordine stabile: ogni commit cambia solo le righe toccate
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write("\n".join(a.riga() for a in tieni) + ("\n" if tieni else ""))
    os.replace(tmp, path)


FILE_RIPARAZIONE_141 = os.path.join(DIR_DATI, "riparazione_v141.txt")
FILE_RECUPERO_144 = os.path.join(DIR_DATI, "recupero_v144.txt")
FILE_DIAGNOSI_VINTED = os.path.join(DIR_DATI, "diagnosi_vinted.txt")


def diagnosi_vinted():
    """v1.6.5: una volta sola (se il file non c'e'). Stesse 5 ricerche in 5 modi, per capire perche' da GitHub
    l'API di Vinted dichiara meno annunci che dal telefono. Non tocca annunci e listino."""
    if os.path.exists(FILE_DIAGNOSI_VINTED) or cffi_requests is None:
        return
    righe = []

    def scrivi(t=""):
        print("   [diagnosi] " + t, flush=True)
        righe.append(t)

    def info(r):
        h = {k.lower(): v for k, v in r.headers.items()}
        ray = h.get("cf-ray", "")
        colo = ray.rsplit("-", 1)[-1] if "-" in ray else "-"
        return f"cache={h.get('cf-cache-status', h.get('x-cache', '-'))} age={h.get('age', '-')} colo={colo}"

    try:
        import curl_cffi
        ver = getattr(curl_cffi, "__version__", "?")
    except Exception:
        ver = "?"
    try:
        scrivi(f"Diagnosi Vinted | {VERSIONE} | {datetime.now(timezone.utc).strftime('%d/%m %H:%M UTC')} | curl_cffi {ver}")
        s = cffi_requests.Session(impersonate="chrome")
        s.headers.update({"Accept-Language": "it-IT,it;q=0.9,en-US;q=0.8,en;q=0.7"})
        h = s.get(DOM_VINTED + "/", timeout=15)
        scrivi(f"home: {h.status_code} {info(h)} | cookie: {', '.join(sorted(s.cookies.keys()))}")
        scrivi("formato: query | variante | HTTP | annunci | totale dichiarato | cache | primo titolo")
        for q in ("nintendo switch", "rollei 35", "calcolatrice hp", "garmin fenix", "playstation 4"):
            scrivi("")
            for variante in ("come_collector", "prezzo_variato", "senza_prezzi", "senza_time"):
                time.sleep(3.5)
                par = [("page", "1"), ("per_page", "96")]
                if variante != "senza_time":
                    par.append(("time", str(int(time.time()))))
                par.append(("search_text", q))
                if variante == "prezzo_variato":
                    par += [("price_from", f"{5 - random.randint(1, 999) / 100000:.5f}"), ("price_to", "3000")]
                elif variante != "senza_prezzi":
                    par += [("price_from", "5"), ("price_to", "3000")]
                if variante != "senza_prezzi":
                    par.append(("currency", "EUR"))
                par.append(("order", "newest_first"))
                try:
                    r = s.get("https://api.vinted.it/svc-catalogue/items?" + urllib.parse.urlencode(par),
                              headers={"Accept": "application/json, text/plain, */*", "Referer": DOM_VINTED + "/catalog"},
                              timeout=15)
                    try:
                        d = r.json()
                    except ValueError:
                        scrivi(f"{q} | {variante} | {r.status_code} | NON JSON | - | {info(r)} | {r.text[:60]!r}")
                        continue
                    it = d.get("items") or []
                    tot = (d.get("pagination") or {}).get("total_entries")
                    primo = (it[0].get("title") or "")[:40] if it else "-"
                    scrivi(f"{q} | {variante} | {r.status_code} | {len(it)} | {tot} | {info(r)} | {primo}")
                    if variante == "come_collector":
                        scrivi("    tracking: " + json.dumps(d.get("search_tracking_params"), ensure_ascii=False)[:160])
                except Exception as e:
                    scrivi(f"{q} | {variante} | errore {type(e).__name__}: {str(e)[:80]}")
            time.sleep(3.5)
            try:
                r = s.get(f"{DOM_VINTED}/catalog?search_text={urllib.parse.quote_plus(q)}&price_from=5&price_to=3000"
                          f"&order=newest_first", timeout=15)
                n_html = len(set(re.findall(r"/items/(\d+)", r.text)))
                scrivi(f"{q} | pagina_html | {r.status_code} | {n_html} | - | {info(r)} | -")
            except Exception as e:
                scrivi(f"{q} | pagina_html | errore {type(e).__name__}: {str(e)[:80]}")
    except Exception as e:
        scrivi(f"diagnosi interrotta: {type(e).__name__}: {str(e)[:120]}")
    try:
        os.makedirs(DIR_DATI, exist_ok=True)
        with open(FILE_DIAGNOSI_VINTED, "w", encoding="utf-8") as f:
            f.write("\n".join(righe) + "\n")
    except Exception as e:
        print(f"   [diagnosi] file non scritto: {e}", flush=True)
URL_RECUPERO_144 = ("https://raw.githubusercontent.com/fantaflopsdr/dati_mercato/"
                    "6e07f3a2f00e7b65400a2e665fbefba3be90e781/dati/annunci.txt")   # ultimo salvataggio sano (18/12 00:25)


def recupera_annunci_144(annunci, now, path=None):
    """v1.4.4, una volta sola: rimette gli annunci persi il 18/12 01:44 prendendoli dal salvataggio delle 00:25.
    Annunci gia' presenti: si tiene la prima volta visto (e il suo prezzo) piu' vecchia. Se lo scaricamento
    fallisce non scrive il segnaposto e riprova alla run dopo. Ritorna (aggiunti, corretti) o None."""
    path = path or FILE_RECUPERO_144
    if os.path.exists(path):
        return None
    import urllib.request
    try:
        with urllib.request.urlopen(URL_RECUPERO_144, timeout=60) as r:
            righe = r.read().decode("utf-8").splitlines()
    except Exception as e:
        print(f"Recupero {VERSIONE}: scaricamento non riuscito ({type(e).__name__}), riprovo alla prossima run", flush=True)
        return None
    if len(righe) < 10000:
        print(f"Recupero {VERSIONE}: file di recupero troppo corto ({len(righe)} righe), niente fatto", flush=True)
        return None
    aggiunti = corretti = 0
    for riga in righe:
        v = Annuncio.da_riga(riga)
        if not v:
            continue
        a = annunci.get(v.id)
        if a is None:
            annunci[v.id] = v
            aggiunti += 1
        elif v.first < a.first:
            a.first, a.p_first = v.first, v.p_first
            a.ctrl, a.prova = max(a.ctrl, v.ctrl), max(a.prova, v.prova)
            corretti += 1
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(f"{VERSIONE}: {aggiunti} annunci rimessi e {corretti} con la prima data corretta, dal salvataggio "
                f"del 18/12 00:25, il {datetime.fromtimestamp(now, timezone.utc).strftime('%d/%m/%Y %H:%M UTC')}\n")
    return aggiunti, corretti


def ripara_usciti_vinted(annunci, now, path=None):
    """v1.4.1, una volta sola: fino alla v1.4.0 il controllo Vinted segnava "uscito" QUALSIASI annuncio
    (la scritta "articolo venduto" e' in ogni pagina). Gli usciti Vinted tornano attivi e vengono ricontrollati
    col controllo nuovo (is_closed). Il file segnaposto in dati/ evita di ripetere la riparazione. Ritorna quanti."""
    path = path or FILE_RIPARAZIONE_141
    if os.path.exists(path):
        return 0
    n = 0
    for a in annunci.values():
        if a.piatt == "Vinted" and a.stato == "V":
            a.stato, a.gone, a.prova = "A", 0.0, 0.0
            a.ctrl = max(a.ctrl, now)                         # resta "attivo" abbastanza per essere ricontrollato
            n += 1
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(f"{VERSIONE}: {n} annunci Vinted 'usciti' rimessi da ricontrollare il "
                f"{datetime.fromtimestamp(now, timezone.utc).strftime('%d/%m/%Y %H:%M UTC')}\n")
    return n


def ricalcola_chiavi(annunci):
    """Riapplica le regole attuali ai titoli gia' salvati: con regole migliori lo storico si ripulisce subito
    (es. "Spatola bimby tm6" non e' piu' un Bimby TM6). Ritorna (tolti, cambiati)."""
    tolti = cambiati = 0
    for uid in list(annunci):
        a = annunci[uid]
        k = chiave_codice(a.titolo)
        if not k:
            del annunci[uid]
            tolti += 1
        elif (a.famiglia, a.chiave) != k:
            a.famiglia, a.chiave = k
            cambiati += 1
    return tolti, cambiati


def registra(annunci, ad, now):
    """Aggiorna o crea l'annuncio. ad: dict(id, piatt, titolo, prezzo, url). Ritorna (chiave|None)."""
    k = chiave_codice(ad["titolo"])
    if not k:
        return None
    famiglia, chiave = k
    a = annunci.get(ad["id"])
    if a is None:
        annunci[ad["id"]] = Annuncio(ad["id"], ad["piatt"], famiglia, chiave, now, now, ad["prezzo"], ad["prezzo"],
                                     "A", 0.0, 0.0, 0.0, ad.get("url", ""), ad["titolo"])
    else:
        a.last, a.p_last = now, ad["prezzo"]
        if a.stato != "A":                                    # riapparso: era un falso "uscito"
            a.stato, a.gone = "A", 0.0
        if ad.get("url"):
            a.url = ad["url"]
    return chiave


# ------------------------------------------------------------------------------
# Download
# ------------------------------------------------------------------------------
def _headers():
    return {
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
        "Accept-Language": "it-IT,it;q=0.9,en-US;q=0.8,en;q=0.7",
        "User-Agent": random.choice(USER_AGENTS),
        "Referer": "https://www.google.it/",
    }


_SESSIONE = None


def sessione():
    global _SESSIONE
    if _SESSIONE is None:
        _SESSIONE = cffi_requests.Session(impersonate="chrome124")
    return _SESSIONE


def _to_float(x, default=0.0):
    try:
        return float(str(x).replace(",", "."))
    except (TypeError, ValueError):
        return default


def trova_subito(obj):
    res = []
    if isinstance(obj, dict):
        if obj.get("kind") == "AdItem" and "subject" in obj:
            res.append(obj)
        for v in obj.values():
            res.extend(trova_subito(v))
    elif isinstance(obj, list):
        for i in obj:
            res.extend(trova_subito(i))
    return res


def prezzo_subito(ad):
    feats = ad.get("features", {})
    if isinstance(feats, dict):
        vp = (feats.get("/price") or {}).get("values", [])
        pv = (vp[0] if vp else {}) if isinstance(vp, list) else vp
        if isinstance(pv, dict):
            return _to_float(pv.get("key", 0))
    return 0.0


def estrai_annunci_subito(testo_html):
    """[ad dict] dalla pagina di ricerca Subito (JSON __NEXT_DATA__). ValueError se la pagina non e' valida."""
    if "__NEXT_DATA__" not in testo_html:
        raise ValueError("pagina Subito senza __NEXT_DATA__")
    tag = BeautifulSoup(testo_html, "html.parser").find("script", id="__NEXT_DATA__")
    dati = json.loads(tag.string)
    out, visti = [], set()
    for ad in trova_subito(dati):
        uid = ad.get("urn", "")
        prezzo = prezzo_subito(ad)
        if not uid or uid in visti or prezzo < PREZZO_MIN or prezzo > PREZZO_MAX:
            continue
        visti.add(uid)
        out.append({"id": uid, "piatt": "Subito", "titolo": ad.get("subject", "") or "", "prezzo": prezzo,
                    "url": (ad.get("urls") or {}).get("default", "")})
    return out


def estrai_annunci_vinted(testo_html):
    """[ad dict] dalla pagina catalogo Vinted (stessa logica dello scanner)."""
    soup = BeautifulSoup(testo_html, "html.parser")
    out, visti = [], set()
    for lk in soup.select("a[href*='/items/']"):
        href = (lk.get("href", "") or "").split("?")[0]
        m = re.search(r"/items/(\d+)", href)
        if not m or m.group(1) in visti:
            continue
        box = lk.parent
        for _ in range(4):
            if box and box.parent and len(box.get_text(strip=True)) < 25:
                box = box.parent
        testo_card = box.get_text(" ", strip=True) if box else lk.get_text(" ", strip=True)
        prezzi = re.findall(r"(\d+[.,]\d{2})\s*€", testo_card)
        if not prezzi:
            continue
        prezzo = _to_float(prezzi[0])                          # prezzo base, senza protezione acquirente
        if prezzo < PREZZO_MIN or prezzo > PREZZO_MAX:
            continue
        im = (box.select_one("img") if box else None) or lk.select_one("img")
        titolo_raw = lk.get("title") or (im.get("alt") if im else "") or testo_card
        titolo = re.split(r",\s*(?:brand|condizioni|taglia)\s*:", titolo_raw, flags=re.IGNORECASE)[0].strip(" ,-|")
        visti.add(m.group(1))
        out.append({"id": "vinted:" + m.group(1), "piatt": "Vinted", "titolo": titolo, "prezzo": prezzo,
                    "url": href if href.startswith("http") else DOM_VINTED + href})
    return out


def scarica_subito(query, pagina=1):
    url = (f"{DOM_SUBITO}/annunci-italia/vendita/usato/?q={urllib.parse.quote_plus(query)}&shp=true"
           f"&ps={PREZZO_MIN}&pe={PREZZO_MAX}" + (f"&o={pagina}" if pagina > 1 else ""))
    r = cffi_requests.get(url, headers=_headers(), impersonate="chrome124", timeout=8)
    if r.status_code != 200:
        raise RuntimeError(f"Subito HTTP {r.status_code}")
    return estrai_annunci_subito(r.text)


_SESSIONE_VINTED = None


def sessione_vinted(nuova=False):
    """v1.6.3: come il monitor sul telefono. Sessione anonima con le intestazioni del browser imitato
    (niente User-Agent diverso a ogni richiesta), prima la home per i cookie, poi l'API del catalogo."""
    global _SESSIONE_VINTED
    if _SESSIONE_VINTED is None or nuova:
        _SESSIONE_VINTED = cffi_requests.Session(impersonate="chrome")
        _SESSIONE_VINTED.headers.update({"Accept-Language": "it-IT,it;q=0.9,en-US;q=0.8,en;q=0.7"})
        try:
            _SESSIONE_VINTED.get(DOM_VINTED + "/", timeout=10)
        except Exception:
            pass
    return _SESSIONE_VINTED


def _numero_vinted(x):
    if isinstance(x, dict):
        x = x.get("amount")
    return _to_float(x if x is not None else 0)


def estrai_annunci_vinted_api(dati):
    """[ad dict] dal JSON di svc-catalogue (stessi campi di estrai_annunci_vinted)."""
    out, visti = [], set()
    for it in (dati or {}).get("items", []) or []:
        iid = str(it.get("id") or "")
        if not iid or iid in visti:
            continue
        prezzo = _numero_vinted(it.get("price"))               # prezzo base, senza protezione acquirente
        if prezzo < PREZZO_MIN or prezzo > PREZZO_MAX:
            continue
        titolo = (it.get("title") or "").strip()
        if not titolo:
            continue
        url = it.get("url") or f"{DOM_VINTED}/items/{iid}"
        if url.startswith("/"):
            url = DOM_VINTED + url
        visti.add(iid)
        out.append({"id": "vinted:" + iid, "piatt": "Vinted", "titolo": titolo, "prezzo": prezzo,
                    "url": url.split("?")[0]})
    return out


def scarica_vinted_api(query, pagina=1):
    """v1.6.3 (non usata dalla 1.6.6: da GitHub dichiara meno annunci): API del catalogo (la stessa del sito e del monitor) al posto della pagina HTML."""
    par = [("page", str(pagina)), ("per_page", "96"), ("time", str(int(time.time()))),
           ("search_text", query), ("price_from", str(PREZZO_MIN)), ("price_to", str(PREZZO_MAX)),
           ("currency", "EUR"), ("order", "newest_first")]
    url = DOM_VINTED.replace("://www.", "://api.") + "/svc-catalogue/items?" + urllib.parse.urlencode(par)
    for tentativo in (1, 2):
        r = sessione_vinted(nuova=(tentativo == 2)).get(url, headers={"Accept": "application/json, text/plain, */*",
                                                                    "Referer": DOM_VINTED + "/catalog"}, timeout=10)
        if r.status_code == 401 and tentativo == 1:          # cookie scaduti: una sessione nuova, come il monitor
            continue
        break
    if r.status_code in (403, 429):
        raise PermissionError(f"Vinted HTTP {r.status_code}")
    if r.status_code != 200:
        raise RuntimeError(f"Vinted HTTP {r.status_code}")
    try:
        dati = r.json()
    except ValueError:
        raise RuntimeError("Vinted: risposta non JSON")
    n = len((dati or {}).get("items") or [])               # v1.6.4: dal telefono le stesse ricerche danno 96 annunci
    tot = ((dati or {}).get("pagination") or {}).get("total_entries")
    if n == 0:
        VINTED_DIAG["vinted_risposta_vuota"] = VINTED_DIAG.get("vinted_risposta_vuota", 0) + 1
    if n < 96:
        VINTED_DIAG["vinted_risposta_corta"] = VINTED_DIAG.get("vinted_risposta_corta", 0) + 1
        VINTED_DIAG.setdefault("vinted_corte_query", []).append(f"{query} {n}/{tot}")
    else:
        VINTED_DIAG["vinted_risposta_piena"] = VINTED_DIAG.get("vinted_risposta_piena", 0) + 1
    return estrai_annunci_vinted_api(dati)


def scarica_vinted(query, pagina=1):
    """v1.6.6: pagina del catalogo (come fino alla 1.6.2), con la sessione coerente sessione_vinted()."""
    url = (f"{DOM_VINTED}/catalog?search_text={urllib.parse.quote_plus(query)}&price_from={PREZZO_MIN}"
           f"&price_to={PREZZO_MAX}&order=newest_first&page={pagina}")
    r = sessione_vinted().get(url, headers={"Referer": DOM_VINTED + "/"}, timeout=10)
    if r.status_code in (403, 429):
        raise PermissionError(f"Vinted HTTP {r.status_code}")
    if r.status_code != 200:
        raise RuntimeError(f"Vinted HTTP {r.status_code}")
    ads = estrai_annunci_vinted(r.text)
    n = len(set(re.findall(r"/items/(\d+)", r.text)))
    chiave = "vinted_pagina_piena" if n >= 90 else ("vinted_pagina_vuota" if n == 0 else "vinted_pagina_corta")
    VINTED_DIAG[chiave] = VINTED_DIAG.get(chiave, 0) + 1
    if n < 90:
        VINTED_DIAG.setdefault("vinted_corte_query", []).append(f"{query} {n}")
    return ads


# ------------------------------------------------------------------------------
# Controllo "annuncio ancora online?"  (euristica da verificare coi primi log)
# ------------------------------------------------------------------------------
# v1.4.1: niente "articolo venduto" (su Vinted c'e' in OGNI pagina: bottone "Visualizza l'articolo venduto")
MARCATORI_USCITO = ("non e' piu' disponibile", "non è più disponibile", "annuncio non disponibile",
                    "annuncio scaduto", "annuncio rimosso", "questo annuncio e' stato venduto")
# Vinted: il dato affidabile e' is_closed (nella pagina compare anche con le virgolette escapate: \"is_closed\":true)
_RE_IS_CLOSED = re.compile(r'is_closed\\*"\s*:\s*(true|false)')


def valuta_pagina_annuncio(status, testo, piatt=""):
    """-> ('uscito', motivo) | ('attivo', '') | ('incerto', motivo)"""
    if status in (404, 410):
        return "uscito", f"http{status}"
    if status != 200:
        return "incerto", f"http{status}"
    if piatt == "Vinted":
        m = _RE_IS_CLOSED.search(testo or "")
        if not m:
            return "incerto", "is_closed_assente"
        return ("uscito", "is_closed") if m.group(1) == "true" else ("attivo", "")
    low = (testo or "").lower()
    for m in MARCATORI_USCITO:
        if m in low:
            return "uscito", "marcatore"
    return "attivo", ""


def controlla_annuncio(a):
    try:
        if a.piatt == "Vinted":
            r = sessione_vinted().get(a.url, headers={"Referer": DOM_VINTED + "/"}, timeout=10)   # v1.6.6
        else:
            r = cffi_requests.get(a.url, headers=_headers(), impersonate="chrome124", timeout=8)
        return valuta_pagina_annuncio(r.status_code, r.text, a.piatt)
    except Exception as e:
        return "incerto", type(e).__name__


def controlla_scomparsi(annunci, visti_run, now, diag, max_controlli=None, scaduto=lambda: False, pausa=None):
    """Controlla gli annunci attivi non comparsi in questa run (ordine: vedi sotto, v1.4.3)."""
    max_controlli = MAX_CONTROLLI_RUN if max_controlli is None else max_controlli
    pausa = pausa or (lambda: time.sleep(random.uniform(PAUSA_MIN, PAUSA_MAX)))
    # v1.4.2: solo annunci comparsi da meno di GIORNI_USCITA_RAPIDA giorni (quelli che possono diventare "usciti in
    # fretta").
    # v1.4.3: l'ordine (prova, first) controllava per primi i PIU' VECCHI mai controllati: con ~2.000 annunci nuovi al
    # giorno e 60 controlli a run, i nuovi venivano controllati solo dopo ~10 giorni (uscite misurate tutte a ~10 giorni,
    # "online >=6h" al 100%). Ora l'ordine e':
    #   0) mai controllati e comparsi da meno di ORE_SOPRAVVIVENZA ore (almeno 30 min): si vede chi sparisce in fretta;
    #   1) gia' controllati da giovani, non ancora certi di essere rimasti ORE_SOPRAVVIVENZA ore (entro 2 giorni);
    #   2) mai controllati piu' vecchi, dal piu' giovane;
    #   3) tutti gli altri, dal controllo piu' vecchio.
    # In ogni gruppo prima i sottoprezzati (prezzo <= 80% della mediana degli attivi della stessa chiave).
    limite = now - GIORNI_USCITA_RAPIDA * 86400
    cand = [a for a in annunci.values() if a.stato == "A" and a.id not in visti_run and a.url and a.first >= limite]
    prezzi = {}
    for a in annunci.values():
        if a.stato == "A" and a.p_last > 0:
            prezzi.setdefault(a.chiave, []).append(a.p_last)
    med = {k: median(v) for k, v in prezzi.items() if len(v) >= 3}
    soglia = ORE_SOPRAVVIVENZA * 3600

    def ordine(a):
        eta = now - a.first
        sotto = a.chiave in med and a.p_last <= 0.8 * med[a.chiave]
        certo = max(a.last, a.ctrl) - a.first >= soglia
        if not a.prova and 1800 <= eta < soglia:
            return (0, not sotto, a.first)                    # il piu' vicino alle 6 ore per primo
        if a.prova and not certo and soglia <= eta < 2 * 86400:
            return (1, not sotto, a.prova)
        if not a.prova and eta >= soglia:
            return (2, not sotto, -a.first)                   # il piu' giovane per primo
        return (3, not sotto, a.prova)
    cand = [a for a in cand if now - a.first >= 1800]
    cand.sort(key=ordine)
    for a in cand[:max_controlli]:
        if scaduto():
            break
        esito, motivo = controlla_annuncio(a)
        chiave_diag = f"controllo_{esito}" + (f"_{motivo}" if motivo else "")
        diag[chiave_diag] = diag.get(chiave_diag, 0) + 1
        a.prova = now
        if esito in ("attivo", "uscito"):
            a.ctrl = now                                      # prova certa: l'esito "incerto" non allunga la vita
        if esito == "uscito":
            a.stato, a.gone = "V", now
        if a.piatt == "Vinted":                               # v1.6.6: stesso ritmo delle ricerche Vinted
            time.sleep(random.uniform(PAUSA_VINTED_MIN, PAUSA_VINTED_MAX))
        else:
            pausa()
    for a in annunci.values():                                # non piu' visti da tempo e senza esito: scaduti
        if a.stato == "A" and now - max(a.last, a.ctrl) > 21 * 86400:
            a.stato = "S"


# ------------------------------------------------------------------------------
# Aggregazione -> prezzi_storici.json
# ------------------------------------------------------------------------------
def percentile(valori, q):
    if not valori:
        return 0.0
    s = sorted(valori)
    return float(s[max(0, min(len(s) - 1, int(len(s) * q)))])


def _filtra(prezzi):
    if len(prezzi) < 5:
        return prezzi
    med = median(prezzi)
    f = [p for p in prezzi if 0.4 * med <= p <= 2.5 * med]
    return f if len(f) >= 3 else prezzi


def aggrega(annunci, now):
    per_chiave = {}
    for a in annunci.values():
        per_chiave.setdefault(a.chiave, []).append(a)
    out = {}
    for chiave, lista in per_chiave.items():
        attivi = [a.p_last for a in lista if a.stato == "A" and now - a.last <= GIORNI_ATTIVO_FINESTRA * 86400]
        usciti = [a for a in lista if a.stato == "V"]
        rapidi = [a for a in usciti if (a.gone - a.first) <= GIORNI_USCITA_RAPIDA * 86400]
        n_tot = len(attivi) + len(usciti)
        if n_tot < MIN_OSSERVAZIONI_EXPORT:
            continue
        richiesti = _filtra(attivi + [a.p_last for a in usciti])
        rif, qualita = None, "insufficiente"
        # v1.3.1: le uscite si filtrano rispetto a TUTTI i prezzi della sigla, non tra loro: se spariscono soprattutto
        # giochi o custodie da 8 euro finiti per errore sotto "nintendo ds", la loro mediana non diventa il riferimento
        med_tutti = median(richiesti) if richiesti else 0
        p_rapidi = [a.p_last for a in rapidi if not med_tutti or 0.4 * med_tutti <= a.p_last <= 2.5 * med_tutti]
        if len(p_rapidi) >= MIN_USCITE_RAPIDE:
            rif = round(median(p_rapidi), 2)
            qualita = "uscita"
        elif len(richiesti) >= MIN_OSSERVAZIONI_RICHIESTI:
            rif = round(percentile(richiesti, 0.25) * SCONTO_RICHIESTI, 2)
            qualita = "richiesti"
        out[chiave] = {
            "famiglia": lista[0].famiglia, "n_attivi": len(attivi), "n_usciti": len(usciti),
            "n_usciti_rapidi": len(rapidi),
            "med": round(median(richiesti), 2) if richiesti else 0, "p25": round(percentile(richiesti, 0.25), 2),
            "giorni_uscita_med": round(median([(a.gone - a.first) / 86400 for a in usciti]), 1) if usciti else None,
            "rif": rif, "qualita": qualita,
        }
    return out


def salva_prezzi(chiavi, now, path=None):
    path = path or FILE_PREZZI
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    doc = {"versione": 1, "regole": VERSIONE, "aggiornato": int(now), "sconto_richiesti": SCONTO_RICHIESTI,
           "chiavi": chiavi,
           # le stesse ricerche le usa lo scanner (v42 le legge da qui): una sola lista, niente doppioni da allineare
           "ricerche": {fam: {"subito": list(qs), "vinted": list(qv)} for fam, qs, qv in NICCHIE}}
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(doc, f, ensure_ascii=False, sort_keys=True, indent=1)
    os.replace(tmp, path)


# ------------------------------------------------------------------------------
# Analisi per la scelta delle nicchie (v1.3)
# ------------------------------------------------------------------------------
def costo_acquisto(a):
    """Costo per chi compra: su Vinted si aggiungono protezione acquisti e spedizione (come nello scanner)."""
    return a.p_first * 1.05 + 0.70 + 4.0 if a.piatt == "Vinted" else a.p_first


def e_occasione(a, rif):
    """True se, al prezzo d'esordio, l'annuncio sarebbe stato un affare secondo le regole dello scanner."""
    if not rif:
        return False
    costo = costo_acquisto(a)
    netto = rif - SPED_RIVENDITA
    return costo > 0 and netto - costo >= PROFITTO_AFFARE and (netto - costo) / costo * 100.0 >= MARGINE_AFFARE


def ore_online(a, now):
    """(ore minime certe online, esito) con esito: 'resta' (online almeno ORE_SOPRAVVIVENZA), 'sparito' (uscito prima)
    oppure None (troppo presto per dirlo). 'first' e' la prima volta che il collector l'ha visto: con una run ogni
    3 ore, gli annunci spariti prima di essere visti non compaiono affatto (la misura e' ottimista)."""
    fine_certa = max(a.last, a.ctrl) if a.stato == "A" else a.last
    ore = max(0.0, (fine_certa - a.first) / 3600.0)
    if ore >= ORE_SOPRAVVIVENZA:
        return ore, "resta"
    if a.stato == "V" and (a.gone - a.first) / 3600.0 < ORE_SOPRAVVIVENZA:
        return ore, "sparito"
    if a.stato == "A" and (now - a.first) / 3600.0 < ORE_SOPRAVVIVENZA:
        return ore, None
    return ore, None


def analisi_nicchie(annunci, chiavi, stat_query, now):
    """Numeri per decidere quali nicchie tenere (criteri in testa al file) e fasce di prezzo delle occasioni."""
    if not annunci:
        return {}, {}, []
    giorni = max(1.0, min(7.0, (now - min(a.first for a in annunci.values())) / 86400.0))
    # "nuovi": alla prima run di una query tutti gli annunci gia' online sembrano nuovi (arretrato). Si contano solo
    # quelli comparsi almeno 4 ore dopo il primo annuncio visto della stessa famiglia.
    inizio_fam = {}
    for a in annunci.values():
        inizio_fam[a.famiglia] = min(inizio_fam.get(a.famiglia, a.first), a.first)
    ric = {}
    for (fam, _piatt, _q), (visti, riconosciuti) in stat_query.items():
        v = ric.setdefault(fam, [0, 0])
        v[0] += visti
        v[1] += riconosciuti
    fam = {}
    for a in annunci.values():
        f = fam.setdefault(a.famiglia, {"nuovi": 0, "sotto": 0, "resta": 0, "sparito": 0, "disp": []})
        if a.first > max(inizio_fam[a.famiglia] + 4 * 3600, now - 7 * 86400):
            f["nuovi"] += 1
        k = chiavi.get(a.chiave)
        if not k or not k["med"] or k["n_attivi"] + k["n_usciti"] < MIN_OSSERVAZIONI_RICHIESTI:
            continue
        if SOGLIA_IMPLAUSIBILE * k["med"] <= a.p_first <= SOGLIA_SOTTOPREZZO * k["med"]:
            f["sotto"] += 1
            _, esito = ore_online(a, now)
            if esito:
                f[esito] += 1
    for k, v in chiavi.items():
        if v["med"] and v["n_attivi"] + v["n_usciti"] >= MIN_OSSERVAZIONI_RICHIESTI:
            f = fam.setdefault(v["famiglia"], {"nuovi": 0, "sotto": 0, "resta": 0, "sparito": 0, "disp": []})
            f["disp"].append((v["med"] - v["p25"]) / v["med"])
    tabella = {}
    for nome, f in fam.items():
        visti, riconosciuti = ric.get(nome, (0, 0))
        valutati = f["resta"] + f["sparito"]
        finestra = (now - max(inizio_fam.get(nome, now) + 4 * 3600, now - 7 * 86400)) / 86400.0
        tabella[nome] = {
            "nuovi_sett": f["nuovi"] * 7.0 / finestra if finestra >= 1.0 else None,
            "pct_ric": (100.0 * riconosciuti / visti) if visti else None,
            "disp": median(f["disp"]) * 100.0 if f["disp"] else None,
            "sotto": f["sotto"], "valutati": valutati,
            "pct_resta": (100.0 * f["resta"] / valutati) if valutati else None,
        }
    fasce = {fa: {"n": 0, "resta": 0, "sparito": 0} for fa in FASCE_PREZZO}
    esempi = []
    for a in annunci.values():
        k = chiavi.get(a.chiave)
        if not k or a.p_first < SOGLIA_IMPLAUSIBILE * k["med"] or not e_occasione(a, k["rif"]):
            continue
        fascia = next((fa for fa in FASCE_PREZZO if a.p_first < fa[1] + 1), FASCE_PREZZO[-1])
        ore, esito = ore_online(a, now)
        fasce[fascia]["n"] += 1
        if esito:
            fasce[fascia][esito] += 1
        esempi.append((a.first, a, k["rif"], ore, esito))
    for fa in fasce.values():
        fa["sett"] = fa["n"] * 7.0 / giorni
    esempi.sort(key=lambda x: x[0], reverse=True)
    return tabella, fasce, esempi[:20]


def giudizio_nicchia(r):
    if r["valutati"] < 5 or r["nuovi_sett"] is None:
        return "pochi dati"
    motivi = []
    if r["nuovi_sett"] is not None and r["nuovi_sett"] < MIN_ANNUNCI_SETTIMANA:
        motivi.append("pochi annunci")
    if r["pct_ric"] is not None and r["pct_ric"] < MIN_RICONOSCIMENTO * 100:
        motivi.append("sigle poco riconosciute")
    if r["pct_resta"] is not None and r["pct_resta"] < 50:
        motivi.append("i sottoprezzati spariscono presto")
    return "adatta" if not motivi else "no: " + ", ".join(motivi)


def _fmt(x, fmt="{:.0f}", vuoto="-"):
    return vuoto if x is None else fmt.format(x)


def righe_analisi(annunci, chiavi, stat_query, now):
    tabella, fasce, esempi = analisi_nicchie(annunci, chiavi, stat_query, now)
    righe = ["## Scelta delle nicchie", "",
             f"Criteri: almeno {MIN_ANNUNCI_SETTIMANA} annunci riconosciuti nuovi a settimana, almeno "
             f"{MIN_RICONOSCIMENTO * 100:.0f}% di titoli riconosciuti, e la maggioranza dei sottoprezzati (prezzo <= "
             f"{SOGLIA_SOTTOPREZZO * 100:.0f}% della mediana della sigla) ancora online dopo {ORE_SOPRAVVIVENZA} ore. "
             "Servono almeno 5 sottoprezzati con esito noto, altrimenti 'pochi dati'.", "",
             "| nicchia | nuovi/settimana | % riconosciuti (ultima run) | dispersione prezzi | sottoprezzati | "
             f"con esito | online >= {ORE_SOPRAVVIVENZA}h | giudizio |", "|---|---|---|---|---|---|---|---|"]
    for nome, r in sorted(tabella.items(), key=lambda kv: -(kv[1]["nuovi_sett"] or 0)):
        righe.append(f"| {nome} | {_fmt(r['nuovi_sett'])} | {_fmt(r['pct_ric'], '{:.0f}%')} | {_fmt(r['disp'], '{:.0f}%')} | "
                     f"{r['sotto']} | {r['valutati']} | {_fmt(r['pct_resta'], '{:.0f}%')} | {giudizio_nicchia(r)} |")
    righe += ["", "Nuovi/settimana: '-' finche' non c'e' almeno un giorno di dati dopo la prima run della nicchia.",
              "Dispersione = quanto il 25° percentile sta sotto la mediana (piu' e' alta, piu' prezzi \"sbagliati\").",
              "", "## Occasioni per fascia di prezzo d'acquisto", "",
              f"Occasione = annuncio che al suo prezzo iniziale sarebbe stato un affare con le regole dello scanner "
              f"(margine >= {MARGINE_AFFARE:.0f}%, profitto >= {PROFITTO_AFFARE:.0f} euro sul riferimento della sigla, "
              f"spedizione {SPED_RIVENDITA:.0f} euro). Sono prezzi RICHIESTI: servono a confrontare le fasce, non a contare "
              "guadagni sicuri.", "",
              f"| fascia | occasioni | a settimana | con esito | online >= {ORE_SOPRAVVIVENZA}h |", "|---|---|---|---|---|"]
    for (lo, hi), f in fasce.items():
        nome = f"{lo}-{hi} euro" if hi < 100000 else f"oltre {lo - 1} euro"
        valutati = f["resta"] + f["sparito"]
        righe.append(f"| {nome} | {f['n']} | {f['sett']:.1f} | {valutati} | "
                     f"{_fmt(100.0 * f['resta'] / valutati if valutati else None, '{:.0f}%')} |")
    righe += ["", "### Ultime occasioni (controllo a occhio: sono vere?)", "",
              "| piattaforma | sigla | prezzo | riferimento | ore online | titolo |", "|---|---|---|---|---|---|"]
    for _, a, rif, ore, esito in esempi:
        stato = f"{ore:.0f}" + (" (sparito)" if a.stato == "V" else "")
        righe.append(f"| {a.piatt} | {a.chiave} | {a.p_first:.0f} | {rif:.0f} | {stato} | {_p(a.titolo)[:60]} |")
    if not esempi:
        righe.append("| - | - | - | - | - | nessuna |")
    return righe + [""]


# ------------------------------------------------------------------------------
# Report
# ------------------------------------------------------------------------------
def scrivi_report(stat_query, chiavi, diag, non_riconosciuti, now, path=None, annunci=None):
    path = path or FILE_REPORT
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    ts = datetime.fromtimestamp(now, timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    righe = [f"# Report mercato ({VERSIONE}) - {ts}", ""]
    if annunci:
        righe += righe_analisi(annunci, chiavi, stat_query, now)
    righe += ["## Riconoscimento per nicchia (ultima run)", "",
             "| nicchia | annunci visti | riconosciuti | % | adatta? |", "|---|---|---|---|---|"]
    per_nicchia = {}
    for (famiglia, _piatt, _q), (visti, riconosciuti) in stat_query.items():
        v = per_nicchia.setdefault(famiglia, [0, 0])
        v[0] += visti
        v[1] += riconosciuti
    for fam, (visti, ric) in sorted(per_nicchia.items()):
        pct = (100.0 * ric / visti) if visti else 0.0
        righe.append(f"| {fam} | {visti} | {ric} | {pct:.0f}% | {'si' if visti >= 20 and pct >= MIN_RICONOSCIMENTO * 100 else 'da valutare'} |")
    righe += ["", "## Per query (ultima run)", "", "| famiglia | piattaforma | query | visti | riconosciuti |", "|---|---|---|---|---|"]
    for (fam, piatt, q), (visti, ric) in sorted(stat_query.items()):
        righe.append(f"| {fam} | {piatt} | {q} | {visti} | {ric} |")
    righe += ["", "## Chiavi con piu' osservazioni", "",
              "| chiave | attivi | usciti | usciti <=14g | mediana | p25 | riferimento | qualita |", "|---|---|---|---|---|---|---|---|"]
    top = sorted(chiavi.items(), key=lambda kv: kv[1]["n_attivi"] + kv[1]["n_usciti"], reverse=True)[:40]
    for k, v in top:
        righe.append(f"| {k} | {v['n_attivi']} | {v['n_usciti']} | {v['n_usciti_rapidi']} | {v['med']} | {v['p25']} | "
                     f"{v['rif'] if v['rif'] is not None else '-'} | {v['qualita']} |")
    righe += ["", "## Diagnostica controlli annunci scomparsi", ""]
    righe += [f"- {k}: {n}" for k, n in sorted(diag.items())] or ["- nessun controllo eseguito"]
    righe += ["", "## Titoli non riconosciuti (campione ultima run)", ""]
    righe += [f"- {t}" for t in non_riconosciuti[:25]] or ["- nessuno"]
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(righe) + "\n")


def aggiorna_non_riconosciuti(nuovi, path=None, massimo=200):
    path = path or FILE_NON_RICONOSCIUTI
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    vecchi = []
    if os.path.exists(path):
        with open(path, encoding="utf-8") as f:
            vecchi = [r.rstrip("\n") for r in f if r.strip()]
    tutti = (vecchi + [_p(t)[:90] for t in nuovi])[-massimo:]
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(tutti) + ("\n" if tutti else ""))


# ------------------------------------------------------------------------------
# Main
# ------------------------------------------------------------------------------
def raccogli(annunci, now, scaduto, pausa, scarica_s=None, scarica_v=None):
    """Scarica tutte le query e registra gli annunci. Ritorna (stat_query, visti_run, non_riconosciuti, diag)."""
    scarica_s = scarica_s or scarica_subito
    scarica_v = scarica_v or scarica_vinted
    stat_query, visti_run, non_ric, diag = {}, set(), [], {}
    subito_ok, vinted_ok = True, True
    errori_di_fila = {"Subito": 0, "Vinted": 0}
    # a rotazione: se il tempo finisce, a restare senza dati non sono sempre le ultime nicchie dell'elenco
    inizio = int(now // (3 * 3600)) % len(NICCHIE)
    for famiglia, q_subito, q_vinted in NICCHIE[inizio:] + NICCHIE[:inizio]:
        for piatt, queries, fn, pagine in (("Subito", q_subito, scarica_s, PAGINE_SUBITO),
                                           ("Vinted", q_vinted, scarica_v, PAGINE_VINTED)):
            for q in queries:
                if scaduto():
                    return stat_query, visti_run, non_ric, diag
                if (piatt == "Subito" and not subito_ok) or (piatt == "Vinted" and not vinted_ok):
                    continue
                visti_q = ric_q = 0
                for pag in range(1, pagine + 1):
                    try:
                        ads = fn(q, pag)
                    except PermissionError as e:
                        print(f"   [!] {e}: stop {piatt} per questa run.", flush=True)
                        vinted_ok = vinted_ok and piatt != "Vinted"
                        subito_ok = subito_ok and piatt != "Subito"
                        break
                    except Exception as e:
                        print(f"   [!] {piatt} '{q}' p{pag}: {type(e).__name__}: {e}", flush=True)
                        diag[f"errore_{piatt.lower()}"] = diag.get(f"errore_{piatt.lower()}", 0) + 1
                        errori_di_fila[piatt] += 1
                        if errori_di_fila[piatt] >= 3:
                            print(f"   [!] 3 errori di fila su {piatt}: stop per questa run.", flush=True)
                            subito_ok = subito_ok and piatt != "Subito"
                            vinted_ok = vinted_ok and piatt != "Vinted"
                        break
                    errori_di_fila[piatt] = 0
                    for ad in ads:
                        visti_q += 1
                        if registra(annunci, ad, now):
                            ric_q += 1
                            visti_run.add(ad["id"])
                        else:
                            non_ric.append(ad["titolo"])
                    if piatt == "Vinted":                    # v1.6.4
                        time.sleep(random.uniform(PAUSA_VINTED_MIN, PAUSA_VINTED_MAX))
                    else:
                        pausa()
                stat_query[(famiglia, piatt, q)] = (visti_q, ric_q)
                print(f"   {piatt} '{q}': {visti_q} visti, {ric_q} riconosciuti", flush=True)
    return stat_query, visti_run, non_ric, diag


def main():
    t0 = time.time()
    now = t0
    scaduto = lambda: (time.time() - t0) > TEMPO_MAX_SEC
    scaduto_raccolta = lambda: (time.time() - t0) > TEMPO_MAX_SEC - RISERVA_CONTROLLI_SEC
    pausa = lambda: time.sleep(random.uniform(PAUSA_MIN, PAUSA_MAX))
    print(f"{VERSIONE} | {datetime.now(timezone.utc).strftime('%d/%m %H:%M UTC')}", flush=True)
    if cffi_requests is None or BeautifulSoup is None:
        print("Mancano curl_cffi o beautifulsoup4.", flush=True)
        return 1
    annunci = carica_annunci()
    n0 = len(annunci)
    riparati = ripara_usciti_vinted(annunci, now)
    recupero = recupera_annunci_144(annunci, now)
    if recupero:
        print(f"Recupero {VERSIONE}: {recupero[0]} annunci rimessi, {recupero[1]} con la prima data corretta", flush=True)
    if riparati:
        print(f"Riparazione {VERSIONE}: {riparati} annunci Vinted segnati 'usciti' per errore -> da ricontrollare", flush=True)
    tolti, cambiati = ricalcola_chiavi(annunci)
    print(f"Regole {VERSIONE}: {tolti} annunci gia' salvati ora esclusi (accessori, giochi, lotti...), "
          f"{cambiati} con chiave aggiornata", flush=True)
    diagnosi_vinted()                                         # v1.6.5: una volta sola
    stat_query, visti_run, non_ric, diag = raccogli(annunci, now, scaduto_raccolta, pausa)
    for k, v in VINTED_DIAG.items():                         # v1.6.4
        diag[k] = ", ".join(v[:40]) if isinstance(v, list) else v
    controlla_scomparsi(annunci, visti_run, now, diag, scaduto=scaduto, pausa=pausa)
    chiavi = aggrega(annunci, now)
    salva_annunci(annunci, now)
    salva_prezzi(chiavi, now)
    campione = random.sample(non_ric, min(25, len(non_ric))) if non_ric else []
    aggiorna_non_riconosciuti(campione)
    scrivi_report(stat_query, chiavi, diag, campione, now, annunci=annunci)
    print(f"Fatto in {time.time() - t0:.0f}s | annunci tracciati: {n0} -> {len(annunci)} | chiavi esportate: {len(chiavi)} | "
          f"controlli: {sum(v for k, v in diag.items() if k.startswith('controllo_'))}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
