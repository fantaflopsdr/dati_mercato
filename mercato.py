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

VERSIONE = "mercato v1.2"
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
TEMPO_MAX_SEC = 9 * 60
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
MIN_RICONOSCIMENTO = 0.70                 # una nicchia e' "adatta" se si riconosce almeno il 70% degli annunci pertinenti

USER_AGENTS = [
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36",
]

# ------------------------------------------------------------------------------
# Query per nicchia: (famiglia, [query Subito], [query Vinted])
# ------------------------------------------------------------------------------
NICCHIE = [
    ("smartwatch", ["garmin forerunner", "garmin fenix", "garmin edge", "garmin venu", "garmin vivoactive",
                    "polar vantage", "suunto"],
                   ["garmin forerunner", "garmin fenix", "garmin edge", "garmin venu", "garmin vivoactive"]),
    ("fotocamera", ["canon eos", "nikon reflex", "sony alpha", "fujifilm x", "lumix"],
                   ["canon eos", "nikon reflex", "sony alpha"]),
    ("obiettivo", ["obiettivo canon ef", "obiettivo nikon af", "obiettivo sigma", "obiettivo tamron",
                   "obiettivo 50mm 1.8", "obiettivo samyang"],
                  ["obiettivo canon", "obiettivo nikon", "obiettivo sigma", "obiettivo 50mm"]),
    ("tastiere-pedali", ["pedale boss", "roland tastiera", "yamaha psr", "yamaha digital piano"],
                        ["pedale boss", "roland tastiera", "yamaha tastiera"]),
    ("cuffie", ["cuffie sony wh", "bose quietcomfort", "sennheiser hd", "beyerdynamic dt"],
               ["cuffie sony", "bose quietcomfort", "sennheiser"]),
    ("action-cam-droni", ["gopro hero", "dji mavic", "dji mini", "dji osmo"],
                         ["gopro hero", "dji"]),
    ("casa", ["dyson v8", "dyson v10", "dyson v11", "bimby tm5", "bimby tm6", "roomba", "folletto vk"],
             ["dyson", "bimby", "roomba"]),
    ("orologi", ["casio g-shock", "casio edifice", "seiko 5", "seiko skx"],
                ["g-shock", "seiko", "casio vintage"]),
    ("console", ["playstation 4 slim", "playstation 2 slim", "nintendo switch", "nintendo 3ds", "game boy advance",
                 "nintendo ds lite", "xbox 360", "psp"],
                ["playstation 4", "nintendo switch", "game boy", "nintendo ds", "psp"]),
    ("calcolatrici", ["hp 48", "hp 50g", "ti-84", "ti-nspire", "casio fx"],
                     ["calcolatrice hp", "calcolatrice texas", "calcolatrice casio"]),
]

# ------------------------------------------------------------------------------
# Riconoscimento della chiave dal titolo (regole fisse, niente AI)
# ------------------------------------------------------------------------------
ESCLUDI = (
    "ricambi", "ricambio", "rotto", "rotta", "rotte", "non funzionante", "non funziona", "guasto", "guasta",
    "per pezzi", "per parti", "difettos", "solo scatola", "scatola vuota", "lotto", "stock", "bundle", "coppia",
    "compatibile", "compatibili", "per garmin", "per canon", "per nikon", "per sony", "per fuji", "per yamaha",
    "per roland", "per boss", "per dyson", "per bimby", "per vorwerk", "per gopro", "per dji", "per bose",
    "per sennheiser", "per beyerdynamic", "per casio", "per seiko", "per hp", "per playstation", "per nintendo",
    "per xbox", "teleconverter", "moltiplicatore", "cuscinetti", "ear pads", "solo gioco", "solo giochi",
)
# titoli che INIZIANO cosi' sono accessori ("Caricabatterie Garmin Forerunner 245"), non il prodotto
ACCESSORI_INIZIO = (
    "batteria", "batterie", "caricabatterie", "caricatore", "cavo", "cinturino", "cinturini", "custodia", "cover",
    "borsa", "tracolla", "paraluce", "filtro", "filtri", "tappo", "supporto", "adattatore", "anello", "manuale",
    "pellicola", "vetro", "protezione", "box", "scatola", "alimentatore", "pedaliera", "libro", "spazzola",
    "tubo", "testina", "gioco", "giochi", "elica", "eliche", "gimbal", "controller", "joypad",
)
KIT_PAROLE = ("kit", "con obiettivo", "+ obiettivo", "con 18", "18-55", "18-135", "18-105", "24-105", "24-70", "28-70")


def _norm(t):
    t = unicodedata.normalize("NFKD", str(t or "")).encode("ascii", "ignore").decode("ascii").lower()
    t = re.sub(r"[_/]+", " ", t)
    return re.sub(r"\s+", " ", t).strip()


def _romano(s):
    return {"1": "i", "2": "ii", "3": "iii", "4": "iv", "5": "v"}.get(s, s)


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
    r"(?P<mod>sq\s*2?|\d{1,4}[a-z]?)\b(?:\s+(?P<var>music|plus|solar|pro|sapphire|mk2|mkii|amoled|dual power))?"
)
_RE_POLAR = re.compile(r"\bpolar\b(?:\s+\w+){0,2}?\s+(vantage\s*[vm]\d?|ignite\s*\d?|grit\s*x\s*(?:pro)?|pacer\s*(?:pro)?"
                       r"|m\d{3}|v\d{3}|a\d{3})\b")
_RE_SUUNTO = re.compile(r"\bsuunto\b(?:\s+\w+){0,2}?\s+(ambit\s*\d?|spartan\s*(?:sport|ultra|trainer)?|9(?:\s*baro)?|"
                        r"7|5|3|core|traverse|vertical)\b")


def _smartwatch(t):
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
    r"\bcanon\b(?:\s+\w+){0,2}?\s*(?:eos\s*)?"
    r"(?P<m>\d{1,2}d[sx]?|\d{3,4}d|(?:r\d{1,2}[a-z]?|r)(?![a-z0-9])|m\d{1,2}(?![a-z0-9])|1d[xs]?)"
    r"(?:\s*mark\s*(?P<mk>iv|iii|ii|i|[1-5]))?"
)
_RE_NIKON = re.compile(r"\b(d(?:\d{2,4}[a-z]?|[1-6][sxh]?)|(?<!nikkor )z\s?\d{1,2}[a-z]?(?!\s*mm)|df)\b(?:\s*(?P<mk>ii|iii|2|3))?")
_RE_SONY = re.compile(
    r"\b(a\d{4}|a7(?:\s?[rsc])?|a9|a1|zv-?e?\d{1,2}|rx\d{2,3}[a-z]*|nex-?\d{1,2}[a-z]?)"
    r"(?:\s*(?P<mk>iv|iii|ii|[2-4]))?(?![a-z0-9])"
)
_RE_FUJI = re.compile(r"\b(x-?(?:t|e|h|s|pro|a|m)\d{1,2}[a-z]?|x100[a-z]?)\b")
_RE_LUMIX = re.compile(r"\blumix\b(?:\s+\w+){0,2}?\s+(g[hx]?\d{1,2}[a-z]?|lx\d{1,2}|tz\d{2,3}|fz\d{2,4}|s\d[a-z]?)\b")
_RE_LENTE = re.compile(r"\b\d{2,3}\s*(?:-\s*\d{2,3})?\s*mm\b")


def _fotocamera_corpo(t):
    """Chiave del solo corpo macchina se il titolo ha marca + sigla; il controllo kit lo fa chiave_codice."""
    if "canon" in t:
        m = _RE_CANON.search(t)
        if m:
            mod = re.sub(r"\s+", "", m.group("m"))
            return "canon eos " + mod + _mark(m.group("mk"))
    if "nikon" in t:
        m = _RE_NIKON.search(t)
        if m:
            return "nikon " + re.sub(r"\s+", "", m.group(1)) + _gen(m.group("mk"))
    if "sony" in t:
        ts = re.sub(r"\b(?:alpha|alfa)\s*(?=\d)", "a", t)          # "alpha 7 iii" -> "a7 iii"
        m = _RE_SONY.search(ts)
        if m:
            return "sony " + re.sub(r"[-\s]", "", m.group(1)) + _gen(m.group("mk"))
    if "fuji" in t:
        m = _RE_FUJI.search(t)
        if m:
            mod = m.group(1)
            if "-" not in mod and mod[1] in "tehsam" and not mod.startswith("x100"):
                mod = mod[0] + "-" + mod[1:]
            return "fujifilm " + mod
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
    "yongnuo": "yongnuo",
}
_RE_FOCALE = re.compile(r"\b(\d{2,3})(?:\s*-\s*(\d{2,3}))?\s*mm\b")
_ATTACCHI = ("ef-s", "ef-m", "ef", "rf-s", "rf", "af-s", "af-p", "af-d", "af", "fe", "m42", "fd", "mft", "e-mount")


def _obiettivo(t):
    marca = next((v for k, v in _MARCHE_OTTICHE.items() if re.search(r"\b" + k + r"\b", t)), None)
    if not marca:
        return None
    m_f = _RE_FOCALE.search(t)
    if not m_f:
        return None
    resto = t[m_f.end() - 2:]                               # parte dopo "mm"
    m_a = (re.search(r"\bf\s*/?\s*(\d(?:[.,]\d)?)(?:\s*-\s*(\d(?:[.,]\d)?))?\s*([gde])?\b", resto)
           or re.search(r"\s(\d[.,]\d)(?:\s*-\s*(\d[.,]\d))?\s*([gde])?\b", resto)      # "f/1.8", "f4" oppure "1.8"
           or re.search(r"(?<!\d)1\s?:\s?(\d(?:[.,]\d)?)(?:\s*-\s*(\d(?:[.,]\d)?))?\s*([gde])?\b", resto))  # "1:1.8D"
    if not m_a:
        return None
    apertura = m_a.group(1).replace(",", ".")
    if float(apertura) < 0.95 or float(apertura) > 8:
        return None
    if m_a.group(2):
        apertura += "-" + m_a.group(2).replace(",", ".")
    suff = m_a.group(3) or ""
    focale = m_f.group(1) + (("-" + m_f.group(2)) if m_f.group(2) else "")
    attacco = next((a for a in _ATTACCHI if re.search(r"(?<![a-z0-9])" + re.escape(a) + r"(?![a-z0-9])", t)), "")
    return f"obiettivo {marca} {focale}mm f{apertura}{suff}" + (f" {attacco}" if attacco else "")


# --- tastiere e pedali --------------------------------------------------------
_RE_BOSS = re.compile(r"\bboss\b(?:\s+\w+){0,3}?\s+([a-z]{2,3}-\d{1,4}[a-z]{0,2})\b")
_RE_ROLAND = re.compile(r"\broland\b(?:\s+\w+){0,3}?\s+([a-z]{1,5}-\d{1,4}[a-z]{0,2}|juno-?(?:ds|di|gi|g))\b")
_RE_YAMAHA = re.compile(r"\byamaha\b(?:\s+\w+){0,3}?\s+(psr[-\s]?[a-z]?\d{2,4}[a-z]?|dgx-?\d{3}|p-?\d{2,3}[a-z]?|ypg-?\d{3}|"
                        r"mx\d{2}|ez-?\d{3})\b")


def _musica(t):
    for marca, rx in (("boss", _RE_BOSS), ("roland", _RE_ROLAND), ("yamaha", _RE_YAMAHA)):
        m = rx.search(t)
        if m:
            return f"{marca} {m.group(1).replace(' ', '-')}"
    return None


# --- cuffie -------------------------------------------------------------------
_RE_SONY_CUFFIE = re.compile(r"\bsony\b(?:\s+\w+){0,2}?\s+(wh|wf)-?\s?(1000x[mx]\d|ch\d{2,3}[a-z]?|xb\d{2,3}[a-z]?|c\d{3})\b")
_RE_BOSE = re.compile(r"\bbose\b(?:\s+\w+){0,3}?\s+(?:(?:quiet\s?comfort|qc)\s?(\d{2})\s*(ii|2)?|(nc\s?700|700))\b")
_RE_SENNHEISER = re.compile(r"\bsennheiser\b(?:\s+\w+){0,2}?\s+(hd\s?\d{2,3}[a-z]{0,2}|ie\s?\d{2,3}[a-z]{0,2}|"
                            r"momentum\s*\d?(?:\s*true wireless)?)\b")
_RE_BEYER = re.compile(r"\bbeyerdynamic\b(?:\s+\w+){0,2}?\s+(dt\s?\d{3,4}[a-z]{0,2})(?:\s+(pro))?(?:.*?\b(\d{2,3})\s*ohm)?")


def _cuffie(t):
    m = _RE_SONY_CUFFIE.search(t)
    if m:
        return f"sony {m.group(1)}-{m.group(2)}"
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
        return "beyerdynamic " + re.sub(r"\s+", "", m.group(1)) + (" pro" if m.group(2) else "") + \
            (f" {m.group(3)}ohm" if m.group(3) else "")
    return None


# --- action cam e droni -------------------------------------------------------
_RE_GOPRO = re.compile(r"\bgopro\b(?:\s+\w+){0,2}?\s*hero\s*-?\s*(\d{1,2})(?:\s*(black|silver|white|session))?")
_RE_GOPRO2 = re.compile(r"\bgopro\b(?:\s+\w+){0,2}?\s*hero\s*(black|silver|white|session)\s*(\d{1,2})?")
_RE_DJI = re.compile(
    r"\bdji\b(?:\s+\w+){0,2}?\s*(mavic\s*(?:mini\s*[23]?|air\s*2s?|2\s*(?:pro|zoom)|3|pro)|"
    r"mini\s*(?:se|2|3|4)(?:\s*pro)?|air\s*(?:2s?|3)|osmo\s*(?:action\s*[2345]?|pocket\s*[23]?|mobile\s*\d|360)|"
    r"tello|spark|phantom\s*\d(?:\s*pro)?|avata|neo)\b")


def _actioncam(t):
    m = _RE_GOPRO.search(t)
    if m:
        return f"gopro hero{m.group(1)}" + (f" {m.group(2)}" if m.group(2) else "")
    m = _RE_GOPRO2.search(t)
    if m and m.group(2):
        return f"gopro hero{m.group(2)} {m.group(1)}"
    m = _RE_DJI.search(t)
    if m:
        return "dji " + re.sub(r"\s+", " ", m.group(1)).strip()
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
_RE_SEIKO = re.compile(r"\bseiko\b(?:\s+\w+){0,5}?\s+(skx\d{3}[a-z]?|snk\d{3}[a-z]?|srpd?\d{2,3}[a-z]?|srp[a-z]\d{2}[a-z0-9]{0,2}|"
                       r"sarb\d{3}|snxs\d{2}|sbdc\d{3}|ssc\d{3})\b")


def _orologi(t):
    m = _RE_GSHOCK.search(t)
    if m:
        return "casio g-shock " + m.group(1).replace("-", "")
    m = _RE_CASIO_W.search(t)
    if m:
        return "casio " + m.group(1).replace("-", "")
    m = _RE_SEIKO.search(t)
    if m:
        return "seiko " + m.group(1)
    return None


# --- console ------------------------------------------------------------------
_CONSOLE = [
    (r"\b(?:playstation|ps)\s?(1|2|3|4|5)\b(?:\s+(super slim|slim|fat|pro|digital edition|digital))?", "playstation"),
    (r"\bpsp\s?(1000|2000|3000|e1000|go|street)?\b", "psp"),
    (r"\b(?:ps\s?vita|playstation vita)\s?(1000|2000)?\b", "ps vita"),
    (r"\b(?:nintendo\s)?(new 3ds xl|new 3ds|3ds xl|3ds|2ds xl|2ds|dsi xl|dsi|ds lite)\b|\bnintendo\s(ds)\b", "nintendo"),
    (r"\bnintendo\s+switch(?:\s+(lite|oled))?\b", "nintendo switch"),               # 'switch' da solo puo' essere uno switch di rete
    (r"\b(?:nintendo\s)?(wii u|wii|gamecube|n64|nintendo 64|snes|super nintendo|nes)\b", "nintendo"),
    (r"\bgame\s?boy\s+(advance sp|advance|color|pocket|classic|micro)\b", "game boy"),
    (r"\bxbox\s+(360(?:\s+(?:slim|e|s))?|one(?:\s+(?:s|x))?|series\s+[sx])\b", "xbox"),
    (r"\b(mega\s?drive|dreamcast|master system)\b", "sega"),
]


_RE_PREFISSO_CONSOLE = re.compile(r"^(?:(?:console|consolle|sony|microsoft|nintendo|usata|usato|originale|vendo)\s+)+")


def _console(t):
    if re.search(r"\b(giochi|gioco|games|videogiochi|bundle|controller|joypad|joystick)\b", t):
        return None                                           # console con giochi/accessori: prezzo non confrontabile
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
_RE_HP = re.compile(r"\b(?:hp|hewlett packard)\b(?:\s+\w+){0,2}?\s*-?\s*(12c|15c|16c|10bii\+?|17bii\+?|19bii|35s|42s|"
                    r"48g[x+]?|48s[x]?|49g\+?|50g|41c[vx]?|28[cs]|32sii|33s|30b|prime)\b")
_RE_TI = re.compile(r"\b(?:texas instruments|texas|ti)[- ]?(?:\s*)(83(?:\s*plus)?(?:\s*ce)?|84(?:\s*plus)?(?:\s*ce)?|89"
                    r"(?:\s*titanium)?|30x(?:\s*ii[bs])?|36x(?:\s*pro)?|92(?:\s*plus)?|nspire(?:\s*cx)?(?:\s*cas)?(?:\s*ii)?)\b")
_RE_CASIO_C = re.compile(r"\bcasio\b(?:\s+\w+){0,2}?\s+(fx-?\d{3,4}[a-z]{0,6}|fx-?cg\d{2}|classpad\s?\d*)\b")


def _calcolatrici(t):
    m = _RE_CASIO_C.search(t)
    if m:
        return "casio " + re.sub(r"\s+", "", m.group(1))
    m = _RE_HP.search(t)
    if m:
        return "hp " + m.group(1)
    m = _RE_TI.search(t)
    if m:
        return "ti-" + re.sub(r"\s+", " ", m.group(1)).strip()
    return None



def chiave_codice(titolo):
    """(famiglia, chiave) se il titolo contiene marca + sigla riconoscibili e non e' lotto/kit/ricambio/accessorio.
    Altrimenti None."""
    t = _norm(titolo)
    if not t or any(x in t for x in ESCLUDI) or t.startswith(ACCESSORI_INIZIO):
        return None
    corpo = _fotocamera_corpo(t)
    if corpo:                                                 # corpo macchina: ma non kit ne' corpo + ottica
        if _RE_LENTE.search(t) or any(k in t for k in KIT_PAROLE):
            return None
        return "fotocamera", corpo
    k = _obiettivo(t)
    if k:
        return "obiettivo", k
    for famiglia, fn in (("calcolatrici", _calcolatrici), ("orologi", _orologi), ("smartwatch", _smartwatch),
                         ("cuffie", _cuffie), ("action-cam-droni", _actioncam), ("casa", _casa),
                         ("console", _console), ("tastiere-pedali", _musica)):
        k = fn(t)
        if k:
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
    tieni.sort(key=lambda a: a.last)
    tieni = tieni[-MAX_RIGHE_ANNUNCI:]                        # se troppi, restano i visti piu' di recente
    tieni.sort(key=lambda a: (a.first, a.id))                 # ordine stabile: ogni commit cambia solo le righe toccate
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write("\n".join(a.riga() for a in tieni) + ("\n" if tieni else ""))
    os.replace(tmp, path)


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


def scarica_vinted(query, pagina=1):
    url = (f"{DOM_VINTED}/catalog?search_text={urllib.parse.quote_plus(query)}&price_from={PREZZO_MIN}"
           f"&price_to={PREZZO_MAX}&order=newest_first&page={pagina}")
    r = sessione().get(url, headers=_headers(), timeout=8)
    if r.status_code in (403, 429):
        raise PermissionError(f"Vinted HTTP {r.status_code}")
    if r.status_code != 200:
        raise RuntimeError(f"Vinted HTTP {r.status_code}")
    return estrai_annunci_vinted(r.text)


# ------------------------------------------------------------------------------
# Controllo "annuncio ancora online?"  (euristica da verificare coi primi log)
# ------------------------------------------------------------------------------
MARCATORI_USCITO = ("non e' piu' disponibile", "non è più disponibile", "annuncio non disponibile",
                    "annuncio scaduto", "annuncio rimosso", "questo annuncio e' stato venduto",
                    "articolo venduto", "\"is_closed\":true", "\"is_closed\": true", "item_is_closed")


def valuta_pagina_annuncio(status, testo):
    """-> ('uscito', motivo) | ('attivo', '') | ('incerto', motivo)"""
    if status in (404, 410):
        return "uscito", f"http{status}"
    if status != 200:
        return "incerto", f"http{status}"
    low = (testo or "").lower()
    for m in MARCATORI_USCITO:
        if m in low:
            return "uscito", "marcatore"
    return "attivo", ""


def controlla_annuncio(a):
    try:
        if a.piatt == "Vinted":
            r = sessione().get(a.url, headers=_headers(), timeout=8)
        else:
            r = cffi_requests.get(a.url, headers=_headers(), impersonate="chrome124", timeout=8)
        return valuta_pagina_annuncio(r.status_code, r.text)
    except Exception as e:
        return "incerto", type(e).__name__


def controlla_scomparsi(annunci, visti_run, now, diag, max_controlli=None, scaduto=lambda: False, pausa=None):
    """Controlla gli annunci attivi non comparsi in questa run (il piu' vecchio controllo per primo)."""
    max_controlli = MAX_CONTROLLI_RUN if max_controlli is None else max_controlli
    pausa = pausa or (lambda: time.sleep(random.uniform(PAUSA_MIN, PAUSA_MAX)))
    cand = [a for a in annunci.values() if a.stato == "A" and a.id not in visti_run and a.url]
    cand.sort(key=lambda a: (a.prova, a.last))             # a rotazione: chi non e' stato provato da piu' tempo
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
        if len(rapidi) >= MIN_USCITE_RAPIDE:
            rif = round(median(_filtra([a.p_last for a in rapidi])), 2)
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
    doc = {"versione": 1, "aggiornato": int(now), "sconto_richiesti": SCONTO_RICHIESTI, "chiavi": chiavi}
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(doc, f, ensure_ascii=False, sort_keys=True, indent=1)
    os.replace(tmp, path)


# ------------------------------------------------------------------------------
# Report
# ------------------------------------------------------------------------------
def scrivi_report(stat_query, chiavi, diag, non_riconosciuti, now, path=None):
    path = path or FILE_REPORT
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    ts = datetime.fromtimestamp(now, timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    righe = [f"# Report mercato ({VERSIONE}) - {ts}", "",
             "## Riconoscimento per nicchia (ultima run)", "",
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
    for famiglia, q_subito, q_vinted in NICCHIE:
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
                    pausa()
                stat_query[(famiglia, piatt, q)] = (visti_q, ric_q)
                print(f"   {piatt} '{q}': {visti_q} visti, {ric_q} riconosciuti", flush=True)
    return stat_query, visti_run, non_ric, diag


def main():
    t0 = time.time()
    now = t0
    scaduto = lambda: (time.time() - t0) > TEMPO_MAX_SEC
    pausa = lambda: time.sleep(random.uniform(PAUSA_MIN, PAUSA_MAX))
    print(f"{VERSIONE} | {datetime.now(timezone.utc).strftime('%d/%m %H:%M UTC')}", flush=True)
    if cffi_requests is None or BeautifulSoup is None:
        print("Mancano curl_cffi o beautifulsoup4.", flush=True)
        return 1
    annunci = carica_annunci()
    n0 = len(annunci)
    stat_query, visti_run, non_ric, diag = raccogli(annunci, now, scaduto, pausa)
    controlla_scomparsi(annunci, visti_run, now, diag, scaduto=scaduto, pausa=pausa)
    chiavi = aggrega(annunci, now)
    salva_annunci(annunci, now)
    salva_prezzi(chiavi, now)
    campione = random.sample(non_ric, min(25, len(non_ric))) if non_ric else []
    aggiorna_non_riconosciuti(campione)
    scrivi_report(stat_query, chiavi, diag, campione, now)
    print(f"Fatto in {time.time() - t0:.0f}s | annunci tracciati: {n0} -> {len(annunci)} | chiavi esportate: {len(chiavi)} | "
          f"controlli: {sum(v for k, v in diag.items() if k.startswith('controllo_'))}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
