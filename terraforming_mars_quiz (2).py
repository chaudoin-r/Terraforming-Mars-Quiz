#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Terraforming Mars - Quiz
========================

A self-contained quiz game about Terraforming Mars cards, milestones and awards. Run it with:

    python terraforming_mars_quiz.py

Every question gives you a CATEGORY (for example "Prelude that grants production",
"Card with a 4 in its requirement", "Award based on tiles" or "Milestone used on the Hellas map").
You have a limited number of seconds to type the name of anything that fits. Capitalisation,
spaces, dashes and punctuation don't matter ("t spacefarer", "Spacefarer" and "T. Spacefarer" are all fine).

Two game modes:
  * One answer per question - name any ONE fitting card before the timer runs out.
  * List as many as you can - name as many fitting cards as you can within the time window
    (the counter shows how many exist; your score is the number of distinct cards you name).

Settings (set on the first screen):
  * game mode
  * number of questions
  * seconds per question
  * question topics: cards only, milestones & awards only, or both mixed together
  * expansions: Base (base + Corporate Era), Official (Base + Prelude 1 & 2, Venus Next,
    Colonies, Turmoil, Promo) or All (everything, including fan expansions)
    For milestones & awards: Base = the Tharsis / Hellas / Elysium sets; Official adds the Venus, Colonies and
    Turmoil ones; All adds the other maps (Amazonis, Arabia Terra, Terra Cimmeria, Utopia Planitia, Vastitas
    Borealis), Ares, Moon, Pathfinders, Underworld and the "modular" random-selection extras.

SEEDS
  Every game has a seed such as  TMQ-7K2M-9X4P-QH3D . The seed contains the settings AND the
  order of the questions, so two people entering the same seed play exactly the same quiz.
  Paste a seed into the Seed box to replay / share a game; leave it empty for a random game.

Requirements: Python 3.8+ with tkinter (included with the standard Windows/macOS installers).
No other files or packages are needed - the data is embedded below.

Command line extras:
    python terraforming_mars_quiz.py --stats            # list categories and how many cards fit each
    python terraforming_mars_quiz.py --questions SEED   # print the questions of a seed (no GUI)
    python terraforming_mars_quiz.py --selftest         # run built-in sanity checks

Card, milestone and award data was generated from the open-source terraforming-mars web implementation
(github.com/terraforming-mars/terraforming-mars). Categories are defined in build_categories()
below - feel free to add your own.
"""
import base64
import json
import re
import sys
import time
import unicodedata
import zlib

# =====================================================================================
#  Categories (edit / extend these!)
#  Each card is a dict with: name, module, kind (project/corporation/prelude), type,
#  cost, tags, requirements, vp, behavior, action, startingMC, initialAction,
#  resourceType, desc (play text) and text (all printed text).
# =====================================================================================
import re

# ---------- helpers over a card record ----------
def beh(c): return c.get('behavior') or {}
def desc(c): return (c.get('desc') or '').lower()
def txt(c): return (c.get('text') or '').lower()
def hasd(c, rx): return re.search(rx, desc(c)) is not None      # on-play description
def hast(c, rx): return re.search(rx, txt(c)) is not None       # everything printed (incl. actions/effects)
def prod(c): return beh(c).get('production') or {}
def posprod(c, r):
    v = prod(c).get(r)
    return isinstance(v, int) and v > 0
def negprod(c, r):
    v = prod(c).get(r)
    return isinstance(v, int) and v < 0
def is_project(c): return c['kind'] == 'project'
def is_corp(c): return c['kind'] == 'corporation'
def is_prelude(c): return c['kind'] == 'prelude'
def reqs(c): return c.get('requirements') or []
def vp_int(c): return c['vp'] if isinstance(c.get('vp'), int) else None

def places_ocean(c):
    return 'ocean' in beh(c) or hasd(c, r'place (an |a |one |two |three |\d+ )?(additional )?ocean') or hast(c, r'action:.{0,100}?place (an|1|one) ocean')
CITY_TILE_TYPES = {3, 20, 37, 43}   # Capital, Ocean City (+New Venice), Red City, New Holland
def places_city(c):
    return 'city' in beh(c) or (beh(c).get('tile') or {}).get('type') in CITY_TILE_TYPES or hasd(c, r'place (a|an|one|1|2|two) (additional )?(city|cities)\b|place [^.]{0,30}\d city tile|place a city on|place a city\b')
def places_greenery(c):
    return 'greenery' in beh(c) or hasd(c, r'place a greenery|place [^.]{0,40}\d greenery tile')
def raises_param(c, p):
    g = beh(c).get('global') or {}
    return ((isinstance(g.get(p), int) and g[p] > 0) or hasd(c, r'(raise|increase) (your |the )?' + p + r'\b')
            or hast(c, r'action:.{0,140}?(raise|increase) (the |your )?' + p + r'\b'))
def gains_tr(c):
    return 'tr' in beh(c) or hasd(c, r'raise (your )?tr\b|increase your tr\b|gain \d+ tr\b|raise tr\b')
def removes_from_others(c):
    return ('removeAnyPlants' in beh(c)
            or hast(c, r'(remove|steal)( up to)? \d+ [^.]{0,30}from any (other )?(player|card)|\bsteal\b')
            or hast(c, r'remove up to \d+ ?m€ from any player')
            or hast(c, r'each opponent loses \d+ ?m€'))
def hurts_any_production(c):
    if c['name'] == 'Utopia Invest':   # its action decreases the player's OWN production
        return False
    return ('decreaseAnyProduction' in beh(c)
            or hast(c, r'(decrease|reduce) any [^.]{0,15}production|and any [^.]{0,6}production')
            or hast(c, r'(all|each) opponents?[^.]{0,25}(decrease|reduce)s?[^.]{0,20}production'))
def draws_cards(c):
    return 'drawCard' in beh(c) or hasd(c, r'draw (a|\d+|two|three|up to \d+) [^.]{0,25}cards?|draw a card')
def stock_gain(c, r):
    s = beh(c).get('stock') or {}
    if isinstance(s.get(r), int) and s[r] > 0: return True
    return r == 'megacredits' and hasd(c, r'\bgain \d+ ?m€(?!\s*(per|for|from|each)\b)')
def sends_delegate(c):
    return 'turmoil' in beh(c) and 'sendDelegates' in beh(c)['turmoil'] or hasd(c, r'\b(place|send|move|add)\b[^.]{0,40}delegate|your own delegate|exchange [^.]{0,40}delegate')
SPECIAL_TILE_CARDS = {'Mining Rights', 'Industrial Center', 'Mining Area', 'Ecological Zone', 'Solar Farm', 'Great Dam',
                      'Luna Trade Station', 'Luna Mining Hub', 'Luna Train Station', 'Lunar Mine Urbanization',
                      'Wetlands', 'Crashlanding', 'Red City', 'Man-made Volcano'}
def places_special_tile(c):
    t = (beh(c).get('tile') or {}).get('type')       # tile types 0/1/2 are greenery / ocean / city
    return (t is not None and t not in (0, 1, 2)) or c['name'] in SPECIAL_TILE_CARDS
def builds_colony(c):
    return hasd(c, r'place a colony|build a colony|place (a|\d) colonies')
def gains_mc_per(c):
    return hast(c, r'gain (\d+ )?m€ (for each|per)|gain m€ equal')
def prod_per(c):
    return hasd(c, r'increase your [^.]{0,12}production \d+ steps? (for each|per)|increase your [^.]{0,12}production by 1 for each')


# ---------- category definitions: (id, group, label, predicate) ----------
def build_categories(tag_names):
    C = []
    def add(i, g, label, pred): C.append((i, g, label, pred))
    P = is_project
    T = lambda t: t.title()
    A = lambda t: ('an ' if t[0] in 'aeiou' else 'a ') + t.title()
    add('notag', 'tags', 'Project card with no tags', lambda c: P(c) and not c['tags'])
    add('notag_event', 'tags', 'Event with no tags', lambda c: P(c) and c['type'] == 'event' and not c['tags'])
    add('notag_active', 'tags', 'Active card (blue) with no tags', lambda c: P(c) and c['type'] == 'active' and not c['tags'])
    add('tags3', 'tags', 'Project card with 3 or more tags', lambda c: P(c) and len(c['tags']) >= 3)
    for t in tag_names:
        add(f'event_{t}', 'tagtype', f'Event with {A(t)} tag', lambda c, t=t: P(c) and c['type'] == 'event' and t in c['tags'])
        add(f'active_{t}', 'tagtype', f'Active card (blue) with {A(t)} tag', lambda c, t=t: P(c) and c['type'] == 'active' and t in c['tags'])
        add(f'auto_{t}', 'tagtype', f'Automated card (green) with {A(t)} tag', lambda c, t=t: P(c) and c['type'] == 'automated' and t in c['tags'])
        add(f'double_{t}', 'tags', f'Card with two or more {T(t)} tags', lambda c, t=t: c['tags'].count(t) >= 2)
    for i, a in enumerate(tag_names):
        for b in tag_names[i + 1:]:
            add(f'pair_{a}_{b}', 'tagpair', f'Project card with both {T(a)} and {T(b)} tags', lambda c, a=a, b=b: P(c) and a in c['tags'] and b in c['tags'])
    # requirements
    add('req_max', 'req', 'Card with a MAX global requirement (e.g. "max 4% oxygen")', lambda c: any(r.get('max') for r in reqs(c)))
    add('req_oxygen', 'req', 'Card with an oxygen requirement', lambda c: any('oxygen' in r for r in reqs(c)))
    add('req_temp', 'req', 'Card with a temperature requirement', lambda c: any('temperature' in r for r in reqs(c)))
    add('req_oceans', 'req', 'Card with an ocean requirement', lambda c: any('oceans' in r for r in reqs(c)))
    add('req_venus', 'req', 'Card with a Venus requirement', lambda c: any('venus' in r for r in reqs(c)))
    add('req_tag', 'req', 'Card with a tag requirement', lambda c: any('tag' in r for r in reqs(c)))
    add('req_cities', 'req', 'Card with a city requirement', lambda c: any('cities' in r for r in reqs(c)))
    add('req_greenery', 'req', 'Card with a greenery requirement', lambda c: any('greeneries' in r for r in reqs(c)))
    add('req_production', 'req', 'Card with a production requirement', lambda c: any('production' in r for r in reqs(c)))
    add('req_party', 'req', 'Card that requires a Turmoil party (ruling party or party leader)', lambda c: any('party' in r or 'partyLeader' in r for r in reqs(c)))
    add('req_two', 'req', 'Card with two or more separate requirements', lambda c: len(reqs(c)) >= 2)
    for n in list(range(1, 17)) + [18, 20, 24]:
        add(f'req_num_{n}', 'reqnum', f'Card with {"an" if n in (8, 11, 18) else "a"} {n} in its requirement', lambda c, n=n: any(isinstance(r.get('count'), int) and abs(r['count']) == n for r in reqs(c)))
    # victory points
    add('vp_neg', 'vp', 'Card with negative VP', lambda c: (vp_int(c) or 0) < 0)
    add('vp_res', 'vp', 'Card with VP based on resources on it', lambda c: isinstance(c['vp'], dict) and 'resourcesHere' in c['vp'])
    add('vp_fixed3', 'vp', 'Card worth 3 or more VP (fixed)', lambda c: (vp_int(c) or 0) >= 3)
    add('vp_fixed1', 'vp', 'Event or automated card worth exactly 1 VP', lambda c: P(c) and c['type'] in ('event', 'automated') and vp_int(c) == 1)
    add('vp_tag', 'vp', 'Card with VP that depends on tags', lambda c: isinstance(c['vp'], dict) and 'tag' in c['vp'])
    add('vp_event', 'vp', 'Event card with VP', lambda c: P(c) and c['type'] == 'event' and c['vp'] is not None)
    # cost
    for n in range(0, 28):
        add(f'cost_{n}', 'cost', f'Project card that costs exactly {n} M€', lambda c, n=n: P(c) and c['cost'] == n)
    add('cost_30', 'cost', 'Project card that costs 30 M€ or more', lambda c: P(c) and c['cost'] >= 30)
    add('cost_cheap', 'cost', 'Project card that costs 5 M€ or less', lambda c: P(c) and c['cost'] <= 5)
    # resources held
    for r, label in (('Animal', 'Card that can hold animals'), ('Microbe', 'Card that can hold microbes'), ('Floater', 'Card that can hold floaters'),
                     ('Science', 'Card that can hold science resources'), ('Data', 'Card that can hold data'), ('Asteroid', 'Card that can hold asteroids'),
                     ('Fighter', 'Card that can hold fighters')):
        add(f'holds_{r}', 'hold', label, lambda c, r=r: c.get('resourceType') == r)
    # effects
    add('ocean', 'effect', 'Card that places an ocean tile', lambda c: P(c) and places_ocean(c))
    add('city', 'effect', 'Project card that places a city tile', lambda c: P(c) and places_city(c))
    add('greenery', 'effect', 'Project card that places a greenery tile', lambda c: P(c) and places_greenery(c))
    add('temp', 'effect', 'Card that raises temperature', lambda c: P(c) and raises_param(c, 'temperature'))
    add('oxy', 'effect', 'Card that raises oxygen (directly or by placing a greenery)', lambda c: P(c) and (raises_param(c, 'oxygen') or places_greenery(c)))
    add('venusraise', 'effect', 'Card that raises the Venus scale', lambda c: P(c) and raises_param(c, 'venus'))
    add('tr', 'effect', 'Project card that raises your TR when played', lambda c: P(c) and gains_tr(c))
    add('removeother', 'effect', 'Card that removes or steals resources from another player', lambda c: removes_from_others(c))
    add('hurtprod', 'effect', "Card that decreases another player's production", lambda c: hurts_any_production(c))
    add('draw', 'effect', 'Project card that draws cards when played', lambda c: P(c) and draws_cards(c))
    add('delegate', 'effect', 'Card that places a delegate', lambda c: sends_delegate(c))
    add('colony', 'effect', 'Card that builds a colony', lambda c: builds_colony(c))
    add('delegate2', 'effect', 'Card that places 2 or more delegates', lambda c: hast(c, r'place (2|3|4|two|three|four) delegates'))
    add('influence', 'effect', 'Card that gives you influence', lambda c: hast(c, r'(\+\d|gain \d) influence'))
    add('special_tile', 'effect', 'Project card that places a special tile (not a city, greenery or ocean)', lambda c: P(c) and places_special_tile(c))
    add('ocean2', 'effect', 'Card that places 2 or more ocean tiles', lambda c: hasd(c, r'place (2|3|4|5|two|three|four) ocean'))
    add('discount', 'effect', 'Card that makes other cards cheaper to play', lambda c: hast(c, r'(pay|cost)s? \d+ m€ less|costs? \d+ less'))
    add('tag_wild', 'tags', 'Card with a wild tag', lambda c: 'wild' in c['tags'])
    for p in ('Mars First', 'Scientists', 'Unity', 'Greens', 'Reds', 'Kelvinists'):
        add('party_' + p.lower().replace(' ', '_'), 'party', f'Card that requires the {p} party to be ruling (or you to have 2 delegates there)',
            lambda c, p=p: any(r.get('party') == p for r in reqs(c)))
    add('permc', 'effect', 'Card that gains M€ for each of something (tags, tiles, resources...)', lambda c: P(c) and gains_mc_per(c))
    add('prodper', 'effect', 'Card that increases production based on a condition (for each tag, tile...)', lambda c: P(c) and prod_per(c))
    add('action', 'effect', 'Active card that has an action', lambda c: P(c) and c['type'] == 'active' and c['action'])
    add('effect_only', 'effect', 'Active card with no action (only an ongoing effect)', lambda c: P(c) and c['type'] == 'active' and not c['action'])
    # production / stock
    for r, nm in (('megacredits', 'M€'), ('steel', 'steel'), ('titanium', 'titanium'), ('plants', 'plant'), ('energy', 'energy'), ('heat', 'heat')):
        add(f'prod_{r}', 'prod', f'Project card that increases your {nm} production', lambda c, r=r: P(c) and posprod(c, r))
        add(f'prod3_{r}', 'prod', f'Project card that increases your {nm} production by 3 or more', lambda c, r=r: P(c) and isinstance(prod(c).get(r), int) and prod(c)[r] >= 3)
        add(f'negprod_{r}', 'prod', f'Project card that decreases your own {nm} production', lambda c, r=r: P(c) and negprod(c, r))
        add(f'stock_{r}', 'prod', f'Project card that gives you {nm} immediately', lambda c, r=r: P(c) and stock_gain(c, r))
    # corporations
    K = is_corp
    add('corp_big', 'corp', 'Corporation that starts with more than 42 M€', lambda c: K(c) and (c['startingMC'] or 0) > 42)
    add('corp_small', 'corp', 'Corporation that starts with 35 M€ or less', lambda c: K(c) and 0 < (c['startingMC'] or 0) <= 35)
    for n in (30, 32, 33, 35, 36, 38, 39, 40, 42, 44, 45, 46, 47, 48, 50):
        add(f'corp_mc_{n}', 'corp', f'Corporation that starts with exactly {n} M€', lambda c, n=n: K(c) and c['startingMC'] == n)
    add('corp_action', 'corp', 'Corporation with an action', lambda c: K(c) and c['action'])
    add('corp_first', 'corp', 'Corporation with a first action', lambda c: K(c) and c['initialAction'])
    add('corp_notag', 'corp', 'Corporation with no tags', lambda c: K(c) and not c['tags'])
    add('corp_2tags', 'corp', 'Corporation with two or more tags', lambda c: K(c) and len(c['tags']) >= 2)
    for t in tag_names:
        add(f'corp_tag_{t}', 'corptag', f'Corporation with {A(t)} tag', lambda c, t=t: K(c) and t in c['tags'])
    add('corp_prod', 'corp', 'Corporation that starts with production', lambda c: K(c) and bool(prod(c)))
    for r, nm in (('steel', 'steel'), ('titanium', 'titanium'), ('plants', 'plants')):
        add(f'corp_start_{r}', 'corp', f'Corporation that starts with {nm}', lambda c, r=r: K(c) and stock_gain(c, r))
    # preludes
    R = is_prelude
    add('pre_prod', 'prelude', 'Prelude that grants production', lambda c: R(c) and any(isinstance(v, int) and v > 0 for v in prod(c).values()))
    add('pre_action', 'prelude', 'Prelude that has an action', lambda c: R(c) and c['action'])
    add('pre_mc', 'prelude', 'Prelude that gives M€', lambda c: R(c) and stock_gain(c, 'megacredits'))
    add('pre_draw', 'prelude', 'Prelude that draws cards', lambda c: R(c) and draws_cards(c))
    add('pre_tile', 'prelude', 'Prelude that places a tile', lambda c: R(c) and ('city' in beh(c) or 'greenery' in beh(c) or 'ocean' in beh(c) or 'tile' in beh(c) or hasd(c, r'place (a|an|\d+) [^.]{0,30}tile')))
    add('pre_tag', 'prelude', 'Prelude with a tag', lambda c: R(c) and bool(c['tags']))
    add('pre_notag', 'prelude', 'Prelude with no tags', lambda c: R(c) and not c['tags'])
    add('pre_param', 'prelude', 'Prelude that raises a global parameter', lambda c: R(c) and (bool(beh(c).get('global')) or hasd(c, r'raise (your |the )?(temperature|oxygen|venus)')))
    add('pre_steel_ti', 'prelude', 'Prelude that gives steel or titanium', lambda c: R(c) and (stock_gain(c, 'steel') or stock_gain(c, 'titanium')))
    add('pre_negprod', 'prelude', 'Prelude that reduces some production', lambda c: R(c) and any(isinstance(v, int) and v < 0 for v in prod(c).values()))
    return C


# =====================================================================================
#  Milestones & awards
#  Each record: name, kind ('milestone'/'award'), desc, boards (maps that use it), compat (expansion needed or None), num
#  (first number in its description).  The traits below are hand-curated - edit them if you disagree!
# =====================================================================================
MA_BOARDS = [   # (key used in data, id slug, label)
    ('tharsis', 'tharsis', 'Tharsis'), ('hellas', 'hellas', 'Hellas'), ('elysium', 'elysium', 'Elysium'),
    ('utopia planitia', 'utopia', 'Utopia Planitia'), ('vastitas borealis', 'vastitas', 'Vastitas Borealis'),
    ('vastitas borealis nova', 'vastitas_nova', 'Vastitas Borealis Nova'), ('t. cimmeria', 'cimmeria', 'Terra Cimmeria'),
    ('terra cimmeria nova', 'cimmeria_nova', 'Terra Cimmeria Nova'), ('arabia terra', 'arabia', 'Arabia Terra'),
    ('amazonis planitia', 'amazonis_pl', 'Amazonis Planitia'), ('amazonis p.', 'amazonis_p', 'Amazonis P.')]
MA_EXPANSIONS = [('venus', 'Venus Next'), ('colonies', 'Colonies'), ('turmoil', 'Turmoil'), ('moon', 'Moon'),
                 ('ares', 'Ares'), ('underworld', 'Underworld'), ('pathfinders', 'Pathfinders')]

# trait codes: tags = counts tags | prod = production | stock = standard resources you hold | cards = cards played / in play
#              hand = cards in hand | tiles = tiles on the board | global = TR / global parameters | cardres = resources on cards
MA_TRAITS = {
    # --- milestones ---
    'Agronomist': 'tags', 'Architect': 'tags', 'Briber': '', 'Builder': 'tags', 'Builder7': 'tags', 'C. Forester': 'prod',
    'Capitalist': 'stock', 'Coastguard': 'tiles', 'Diversifier': 'tags', 'Ecologist': 'tags', 'Economizer': 'prod',
    'Energizer': 'prod', 'Engineer': 'prod', 'Farmer': 'cardres', 'Firestarter': 'stock', 'Forester': 'prod',
    'Fundraiser': 'prod', 'Gambler': '', 'Gardener': 'tiles', 'Generalist': 'prod', 'Geologist': 'tiles', 'Hoverlord': 'cardres',
    'Hydrologist': 'global', 'Irrigator': 'tiles', 'Land Specialist': 'tiles', 'Landshaper': 'tiles', 'Legend': 'cards',
    'Legend4': 'cards', 'Lobbyist': '', 'Lunarchitect': 'tiles', 'Martian': 'tags', 'Mayor': 'tiles', 'Merchant': 'stock',
    'Merchant3': 'stock', 'Metallurgist': 'prod', 'Minimalist': 'hand', 'Networker': 'tiles', 'One Giant Step': 'tags',
    'Philantropist': 'cards', 'Pioneer': '', 'Planetologist': 'tags', 'Planner': 'hand', 'Polar Explorer': 'tiles',
    'Producer': 'prod', 'Purifier': 'tiles', 'Researcher': 'tags', 'Rim Settler': 'tags', 'Risktaker': 'cards', 'Smith': 'prod',
    'T. Spacefarer': 'tags', 'Spacefarer4': 'tags', 'Specialist': 'prod', 'Sponsor': 'cards', 'T. Collector': 'cards',
    'Tactician': 'cards', 'Tactician4': 'cards', 'Terra Pioneer': 'tiles', 'Terraformer': 'global', 'Terraformer29': 'global',
    'Terran': 'tags', 'Thawer': 'global', 'Trader': 'cardres', 'Tradesman': 'cardres', 'Tropicalist': 'tiles', 'Tunneler': '',
    'Tycoon': 'cards', 'Tycoon10': 'cards', 'V. Electrician': 'tags', 'V. Spacefarer': 'tags',
    # --- awards ---
    'A. Engineer': 'cards', 'A. Manufacturer': 'cards', 'A. Zoologist': 'cardres', 'Administrator': 'cards', 'Banker': 'prod',
    'Benefactor': 'global', 'Biologist': 'tags', 'Blacksmith': 'prod', 'Botanist': 'prod', 'Celebrity': 'cards',
    'Collector': 'stock cardres', 'Constructor': 'tiles', 'Contractor': 'tags', 'Cosmic Settler': 'tiles', 'Cultivator': 'tiles',
    'Curator': 'tags', 'Desert Settler': 'tiles', 'Electrician': 'tags', 'Entrepreneur': 'tiles', 'Estate Dealer': 'tiles',
    'Excavator': '', 'Excentric': 'cardres', 'Forecaster': 'cards', 'Founder': 'tiles', 'Full Moon': 'tags', 'Highlander': 'tiles',
    'Incorporator': 'cards', 'Industrialist': 'stock', 'Innovator': 'cards', 'Investor': 'tags', 'Kingpin': 'tags',
    'Landlord': 'tiles', 'Landscaper': 'tiles', 'Lunar Magnate': 'tiles', 'Magnate': 'cards', 'Manufacturer': 'prod',
    'Metropolist': 'tiles', 'Miner': 'stock', 'Mogul': 'prod', 'Naturalist': 'prod', 'Physicist': 'tags', 'Politician': '',
    'Promoter': 'cards', 'Rugged': 'tiles', 'Scientist': 'tags', 'Space Baron': 'tags', 'Suburbian': 'tiles', 'T. Politician': '',
    'Thermalist': 'stock', 'Tourist': 'tiles', 'Traveller': 'tags', 'Urbanist': 'tiles', 'Venuphile': 'tags', 'Visionary': 'hand',
    'Voyager': 'tags', 'Warmonger': 'cards', 'Zoologist': 'cardres',
}
# which tags a tag-based milestone/award counts (Diversifier / Curator count "different" / "any one" tags, so none in particular)
MA_TAGS = {
    'Agronomist': 'plant', 'Architect': 'city', 'Builder': 'building', 'Builder7': 'building', 'Ecologist': 'plant microbe animal',
    'Martian': 'mars', 'One Giant Step': 'moon', 'Planetologist': 'earth venus jovian', 'Researcher': 'science', 'Rim Settler': 'jovian',
    'T. Spacefarer': 'space', 'Spacefarer4': 'space', 'Terran': 'earth', 'V. Electrician': 'power', 'V. Spacefarer': 'space',
    'Biologist': 'animal plant microbe', 'Contractor': 'building', 'Electrician': 'power', 'Full Moon': 'moon', 'Investor': 'earth',
    'Kingpin': 'crime', 'Physicist': 'science space', 'Scientist': 'science', 'Space Baron': 'space', 'Traveller': 'jovian earth',
    'Venuphile': 'venus', 'Voyager': 'jovian',
}


def ma_traits(r):
    return set(MA_TRAITS.get(r['name'], '').split())


def ma_tags(r):
    return set(MA_TAGS.get(r['name'], '').split())


def ma_module(r):
    """Which 'expansion bucket' a milestone/award belongs to (used to filter by the quiz's expansion setting)."""
    if r['compat']:
        return r['compat']
    if any(b in ('tharsis', 'hellas', 'elysium') for b in r['boards']):
        return 'base'
    return 'maps' if r['boards'] else 'modular'      # other maps / only used in random "modular" selection


def build_ma_categories(tag_names):
    C = []
    def add(i, g, label, pred): C.append((i, g, label, pred))
    ms = lambda r: r['kind'] == 'milestone'
    aw = lambda r: r['kind'] == 'award'
    both = lambda r: True
    for pre, kind, K in (('ms', ms, 'Milestone'), ('aw', aw, 'Award')):
        add(f'{pre}_tags', pre, f'{K} based on tags in play', lambda r, kind=kind: kind(r) and 'tags' in ma_traits(r))
        add(f'{pre}_prod', pre, f'{K} based on production', lambda r, kind=kind: kind(r) and 'prod' in ma_traits(r))
        add(f'{pre}_stock', pre, f'{K} based on standard resources you hold (M€, steel, titanium, plants, energy, heat)',
            lambda r, kind=kind: kind(r) and 'stock' in ma_traits(r))
        add(f'{pre}_stdres', pre, f'{K} based on standard resources or on production of them',
            lambda r, kind=kind: kind(r) and bool(ma_traits(r) & {'stock', 'prod'}))
        add(f'{pre}_anyres', pre, f'{K} based on resources of any kind (held, produced or on cards)',
            lambda r, kind=kind: kind(r) and bool(ma_traits(r) & {'stock', 'prod', 'cardres'}))
        add(f'{pre}_cardres', pre, f'{K} based on resources placed on cards', lambda r, kind=kind: kind(r) and 'cardres' in ma_traits(r))
        add(f'{pre}_cards', pre, f'{K} based on the cards you have played / have in play', lambda r, kind=kind: kind(r) and 'cards' in ma_traits(r))
        add(f'{pre}_hand', pre, f'{K} based on cards in your hand', lambda r, kind=kind: kind(r) and 'hand' in ma_traits(r))
        add(f'{pre}_tiles', pre, f'{K} based on tiles', lambda r, kind=kind: kind(r) and 'tiles' in ma_traits(r))
        add(f'{pre}_global', pre, f'{K} based on your TR or on the global parameters you raised', lambda r, kind=kind: kind(r) and 'global' in ma_traits(r))
        add(f'{pre}_exp', 'maexp', f'{K} that needs an expansion', lambda r, kind=kind: kind(r) and bool(r['compat']))
        add(f'{pre}_multimap', 'maexp', f'{K} that is used on more than one map',
            lambda r, kind=kind: kind(r) and len([b for b in r['boards'] if b in [x[0] for x in MA_BOARDS]]) >= 2)
        for key, slug, label in MA_BOARDS:
            add(f'{pre}_map_{slug}', 'mamap', f'{K} used on the {label} map', lambda r, kind=kind, key=key: kind(r) and key in r['boards'])
    for key, slug, label in MA_BOARDS:
        add(f'ma_map_{slug}', 'mamap', f'Milestone or award used on the {label} map', lambda r, key=key: key in r['boards'])
    for key, label in MA_EXPANSIONS:
        add(f'ma_exp_{key}', 'maexp', f'Milestone or award that needs the {label} expansion', lambda r, key=key: r['compat'] == key)
    for t in tag_names:
        add(f'ma_tag_{t}', 'maexp', f'Milestone or award that counts {t.title()} tags', lambda r, t=t: t in ma_tags(r))
    for n in (2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 16):
        add(f'ms_num_{n}', 'ms', f'Milestone with the number {n} in its description', lambda r, n=n: r['kind'] == 'milestone' and r['num'] == n)
    return C

# =====================================================================================
#  Game logic
# =====================================================================================
APP_TITLE = 'Terraforming Mars - Quiz'
MIN_ANSWERS = 3          # a category is only asked if at least this many cards fit (in the chosen expansions)
SEED_VERSION = 3
RNG_BITS = 31
TOPICS = [
    ('both', 'Cards + milestones & awards', 'Mostly card categories with some milestone / award questions mixed in'),
    ('cards', 'Cards only', 'Only card categories'),
    ('ma', 'Milestones & awards only', 'Only questions about milestones and awards (name them, e.g. "Milestone used on the Hellas map")'),
]
TOPIC_KEYS = [m[0] for m in TOPICS]
# which milestones / awards exist in each expansion setting (see ma_module() above).  Maps other than Tharsis / Hellas /
# Elysium and the random-selection "modular" extras only appear under "Everything".
MA_MODULES = {'base': {'base'}, 'official': {'base', 'venus', 'colonies', 'turmoil'}, 'all': None}
PLAY_MODES = [
    ('single', 'One answer per question', 'Name one fitting answer before time runs out'),
    ('list', 'List as many as you can', 'Name as many fitting answers as possible within the time window'),
]
PLAY_KEYS = [m[0] for m in PLAY_MODES]
PLAY_DEFAULT_SECS = {'single': 30, 'list': 60}
MODES = [
    ('base', 'Base game', 'Base game + Corporate Era',
     {'base', 'corpera'}),
    ('official', 'Official expansions', 'Base + Prelude 1 & 2, Venus Next, Colonies, Turmoil, Promo',
     {'base', 'corpera', 'prelude', 'prelude2', 'venus', 'colonies', 'turmoil', 'promo'}),
    ('all', 'Everything', 'All of the above plus Community, Ares, Moon, Pathfinders, Starwars, Underworld...', None),
]
MODE_KEYS = [m[0] for m in MODES]
TAG_NAMES = ['building', 'space', 'science', 'earth', 'plant', 'power', 'venus', 'jovian',
             'city', 'microbe', 'animal', 'moon', 'mars', 'crime']
MAX_QUESTIONS = 100
MIN_SECONDS, MAX_SECONDS = 5, 255

_DB = None
_MA = None
_CATEGORIES = None
_MA_IDS = set()
_MA_POOL_CACHE = {}
_POOL_CACHE = {}
_ANSWER_CACHE = {}


def load_db():
    global _DB
    if _DB is None:
        _DB = json.loads(zlib.decompress(base64.b64decode(''.join(_DB_BLOB.split()))).decode('utf-8'))
    return _DB


def load_ma():
    global _MA
    if _MA is None:
        _MA = json.loads(zlib.decompress(base64.b64decode(''.join(_MA_BLOB.split()))).decode('utf-8'))
    return _MA


def categories():
    global _CATEGORIES
    if _CATEGORIES is None:
        ma = build_ma_categories(TAG_NAMES)
        _MA_IDS.update(c[0] for c in ma)
        _CATEGORIES = build_categories(TAG_NAMES) + ma
    return _CATEGORIES


def is_ma_cat(cat_id):
    categories()
    return cat_id in _MA_IDS


def ma_pool_for(mode):
    if mode not in _MA_POOL_CACHE:
        mods = MA_MODULES[mode]
        _MA_POOL_CACHE[mode] = [r for r in load_ma() if mods is None or ma_module(r) in mods]
    return _MA_POOL_CACHE[mode]


def ma_aliases(name):
    """'T. Spacefarer' can also be typed as 'Spacefarer'; 'Merchant3' as 'Merchant'."""
    out = {norm(name)}
    out.add(norm(re.sub(r'^[A-Z]\.\s*', '', name)))
    out.add(norm(re.sub(r'\d+$', '', name)))
    return set(o for o in out if o)


def describe(cat_id, name):
    """One-line explanation of a milestone / award (empty for cards)."""
    if is_ma_cat(cat_id):
        for r in load_ma():
            if r['name'] == name:
                return r['desc'].rstrip('.')
    return ''


def norm(s):
    """Lower-case and drop everything except letters/digits so 'Nitrogen-Rich  asteroid' == 'nitrogenrichasteroid'."""
    s = unicodedata.normalize('NFKD', s)
    s = ''.join(ch for ch in s if not unicodedata.combining(ch))
    return re.sub(r'[^a-z0-9]', '', s.lower())


def pool_for(mode):
    if mode not in _POOL_CACHE:
        mods = dict((m[0], m[3]) for m in MODES)[mode]
        _POOL_CACHE[mode] = [c for c in load_db() if mods is None or c['module'] in mods]
    return _POOL_CACHE[mode]


def answers_for(mode, cat_id):
    """Cards (in the chosen expansions) that fit the category."""
    key = (mode, cat_id)
    if key not in _ANSWER_CACHE:
        pred = [c for c in categories() if c[0] == cat_id][0][3]
        pool = ma_pool_for(mode) if is_ma_cat(cat_id) else pool_for(mode)
        _ANSWER_CACHE[key] = sorted((c['name'] for c in pool if pred(c)), key=str.lower)
    return _ANSWER_CACHE[key]


def available_categories(mode, topics='both'):
    out = []
    for c in categories():
        if topics != 'both' and is_ma_cat(c[0]) != (topics == 'ma'):
            continue
        if len(answers_for(mode, c[0])) >= MIN_ANSWERS:
            out.append(c)
    return out


# ---- deterministic RNG (so a seed gives the same quiz on every Python version) ----
class RNG:
    MASK = (1 << 64) - 1

    def __init__(self, seed):
        self.s = seed & self.MASK

    def next(self):
        self.s = (self.s + 0x9E3779B97F4A7C15) & self.MASK
        z = self.s
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & self.MASK
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & self.MASK
        return z ^ (z >> 31)

    def below(self, n):
        return self.next() % n


def make_questions(mode, count, rng_seed, topics='both'):
    """Returns a list of (category_id, label) chosen deterministically from the seed."""
    cats = sorted(available_categories(mode, topics), key=lambda c: (c[1], c[0]))
    if not cats:
        raise ValueError('No question categories are available for that selection.')
    groups = {}
    for cid, grp, label, _ in cats:
        groups.setdefault(grp, []).append((cid, label))
    rng = RNG(rng_seed)
    used, out, last_group = set(), [], None
    while len(out) < count:
        open_groups = sorted(g for g, items in groups.items() if any(cid not in used for cid, _ in items))
        if not open_groups:
            used.clear()
            continue
        choices = [g for g in open_groups if g != last_group] or open_groups
        g = choices[rng.below(len(choices))]
        items = [it for it in groups[g] if it[0] not in used]
        cid, label = items[rng.below(len(items))]
        used.add(cid)
        last_group = g
        out.append((cid, label))
    return out


# ---- seeds ----
_ALPHABET = '0123456789ABCDEFGHJKMNPQRSTVWXYZ'   # Crockford base32


def _checksum(payload):
    s = 0
    while payload:
        s ^= payload & 31
        payload >>= 5
    return s


def encode_seed(mode, count, seconds, rng_seed, play='single', topics='both'):
    payload = SEED_VERSION
    payload = (payload << 1) | PLAY_KEYS.index(play)
    payload = (payload << 2) | MODE_KEYS.index(mode)
    payload = (payload << 2) | TOPIC_KEYS.index(topics)
    payload = (payload << 7) | (count - 1)
    payload = (payload << 8) | seconds
    payload = (payload << RNG_BITS) | (rng_seed & ((1 << RNG_BITS) - 1))
    n = (payload << 5) | _checksum(payload)
    chars = []
    for _ in range(12):
        chars.append(_ALPHABET[n & 31])
        n >>= 5
    s = ''.join(reversed(chars))
    return 'TMQ-%s-%s-%s' % (s[0:4], s[4:8], s[8:12])


def decode_seed(text):
    """Returns (expansion_mode, count, seconds, rng_seed, play_mode, topics) or raises ValueError."""
    t = re.sub(r'[^0-9A-Za-z]', '', text or '').upper()
    if t.startswith('TMQ'):
        t = t[3:]
    t = t.replace('O', '0').replace('I', '1').replace('L', '1').replace('U', 'V')
    if len(t) != 12 or any(ch not in _ALPHABET for ch in t):
        raise ValueError('That does not look like a valid seed (expected something like TMQ-7K2M-9X4P-QH3D).')
    n = 0
    for ch in t:
        n = (n << 5) | _ALPHABET.index(ch)
    check, payload = n & 31, n >> 5
    if _checksum(payload) != check:
        raise ValueError('Seed check failed - there is probably a typo in it.')
    rng_seed = payload & ((1 << RNG_BITS) - 1)
    payload >>= RNG_BITS
    seconds = payload & 255
    payload >>= 8
    count = (payload & 127) + 1
    payload >>= 7
    ti = payload & 3
    payload >>= 2
    mi = payload & 3
    payload >>= 2
    pi = payload & 1
    payload >>= 1
    if payload != SEED_VERSION:
        raise ValueError('This seed was made by a different version of the quiz.')
    if mi >= len(MODE_KEYS) or ti >= len(TOPIC_KEYS) or seconds < MIN_SECONDS or count > MAX_QUESTIONS:
        raise ValueError('Seed contains invalid settings.')
    return MODE_KEYS[mi], count, seconds, rng_seed, PLAY_KEYS[pi], TOPIC_KEYS[ti]


def check_answer(mode, cat_id, guess):
    """Returns ('ok', name) | ('wrong', name) | ('outside', name) | ('unknown', None)."""
    g = norm(guess)
    if not g:
        return ('unknown', None)
    if is_ma_cat(cat_id):
        return _check_ma(mode, cat_id, g)
    fits = dict((norm(n), n) for n in answers_for(mode, cat_id))
    if g in fits:
        return ('ok', fits[g])
    in_pool = dict((norm(c['name']), c['name']) for c in pool_for(mode))
    if g in in_pool:
        return ('wrong', in_pool[g])
    everything = dict((norm(c['name']), c['name']) for c in load_db())
    if g in everything:
        return ('outside', everything[g])
    return ('unknown', None)


def _check_ma(mode, cat_id, g):
    fits = answers_for(mode, cat_id)
    for n in fits:                                   # exact names first, then friendly aliases
        if norm(n) == g:
            return ('ok', n)
    for n in fits:
        if g in ma_aliases(n):
            return ('ok', n)
    for r in ma_pool_for(mode):                      # a real milestone / award, but not one that fits
        if g in ma_aliases(r['name']):
            return ('wrong', r['name'])
    for r in load_ma():
        if g in ma_aliases(r['name']):
            return ('outside', r['name'])
    return ('unknown', None)


# =====================================================================================
#  GUI
# =====================================================================================
def run_gui(mainloop=True):
    import random as _random
    import tkinter as tk
    from tkinter import ttk

    try:                                       # crisp text on high-DPI Windows screens
        import ctypes
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        pass

    BG, PANEL, FG, MUTED = '#14181f', '#1d232d', '#e8ecf2', '#8a94a6'
    ACCENT, GOOD, BAD, WARN = '#e0703a', '#5fd38d', '#f0626e', '#f2c14e'

    class App(tk.Tk):
        def __init__(self):
            super().__init__()
            self.title(APP_TITLE)
            self.configure(bg=BG)
            self.geometry('860x850')
            self.minsize(760, 760)
            self.fnt = 'Segoe UI' if sys.platform.startswith('win') else 'Helvetica'
            style = ttk.Style(self)
            try:
                style.theme_use('clam')
            except tk.TclError:
                pass
            style.configure('TFrame', background=BG)
            style.configure('Panel.TFrame', background=PANEL)
            style.configure('TLabel', background=BG, foreground=FG, font=(self.fnt, 11))
            style.configure('Panel.TLabel', background=PANEL, foreground=FG, font=(self.fnt, 11))
            style.configure('Muted.TLabel', background=BG, foreground=MUTED, font=(self.fnt, 10))
            style.configure('PanelMuted.TLabel', background=PANEL, foreground=MUTED, font=(self.fnt, 10))
            style.configure('TRadiobutton', background=PANEL, foreground=FG, font=(self.fnt, 11),
                            indicatorbackground='#2a3240', indicatorforeground='#2a3240')
            style.map('TRadiobutton', background=[('active', PANEL)], foreground=[('active', FG)],
                      indicatorbackground=[('selected', ACCENT), ('!selected', '#2a3240')],
                      indicatorforeground=[('selected', '#ffffff'), ('!selected', '#2a3240')])
            style.configure('TButton', font=(self.fnt, 11), padding=8)
            style.configure('Accent.TButton', font=(self.fnt, 12, 'bold'), padding=10, background=ACCENT, foreground='#ffffff')
            style.map('Accent.TButton', background=[('active', '#f08350'), ('disabled', '#555')])
            style.configure('TSpinbox', padding=4)
            style.configure('Timer.Horizontal.TProgressbar', troughcolor=PANEL, background=ACCENT, thickness=10)
            self.container = ttk.Frame(self)
            self.container.pack(fill='both', expand=True)
            self.settings = {'mode': 'official', 'count': 10, 'seconds': 30, 'play': 'single', 'topics': 'both'}
            self.show_setup()

        def clear(self):
            for w in self.container.winfo_children():
                w.destroy()
            self.unbind('<Return>')

        # ------------------------------------------------------------ setup screen
        def show_setup(self, message=''):
            self.clear()
            f = ttk.Frame(self.container)
            f.pack(fill='both', expand=True, padx=40, pady=24)
            tk.Label(f, text='TERRAFORMING MARS', bg=BG, fg=ACCENT, font=(self.fnt, 11, 'bold')).pack(anchor='w')
            tk.Label(f, text='Mars Quiz', bg=BG, fg=FG, font=(self.fnt, 30, 'bold')).pack(anchor='w')
            ttk.Label(f, style='Muted.TLabel', text='Name the cards, milestones and awards that fit each category before the clock runs out.').pack(anchor='w', pady=(0, 14))

            panel = ttk.Frame(f, style='Panel.TFrame')
            panel.pack(fill='x')
            inner = ttk.Frame(panel, style='Panel.TFrame')
            inner.pack(fill='x', padx=22, pady=16)

            self.v_count = tk.StringVar(value=str(self.settings['count']))
            self.v_secs = tk.StringVar(value=str(self.settings['seconds']))
            self.v_mode = tk.StringVar(value=self.settings['mode'])
            self.v_play = tk.StringVar(value=self.settings['play'])
            self.v_topics = tk.StringVar(value=self.settings['topics'])
            self.v_seed = tk.StringVar(value='')

            ttk.Label(inner, style='Panel.TLabel', text='Game mode').pack(anchor='w', pady=(0, 2))
            for key, name, detail in PLAY_MODES:
                r = ttk.Frame(inner, style='Panel.TFrame')
                r.pack(fill='x', anchor='w')
                ttk.Radiobutton(r, text=name, value=key, variable=self.v_play, command=self.on_play_change).pack(side='left')
                ttk.Label(r, style='PanelMuted.TLabel', text='  ' + detail).pack(side='left')

            row = ttk.Frame(inner, style='Panel.TFrame')
            row.pack(fill='x', pady=(12, 4))
            ttk.Label(row, style='Panel.TLabel', text='Number of questions', width=24).pack(side='left')
            ttk.Spinbox(row, from_=1, to=MAX_QUESTIONS, width=6, textvariable=self.v_count).pack(side='left')
            row = ttk.Frame(inner, style='Panel.TFrame')
            row.pack(fill='x', pady=4)
            ttk.Label(row, style='Panel.TLabel', text='Seconds per question', width=24).pack(side='left')
            ttk.Spinbox(row, from_=MIN_SECONDS, to=MAX_SECONDS, width=6, textvariable=self.v_secs).pack(side='left')

            ttk.Label(inner, style='Panel.TLabel', text='Question topics').pack(anchor='w', pady=(12, 2))
            r = ttk.Frame(inner, style='Panel.TFrame')
            r.pack(fill='x', anchor='w')
            for key, name, detail in TOPICS:
                ttk.Radiobutton(r, text=name, value=key, variable=self.v_topics, command=self.update_info).pack(side='left', padx=(0, 18))

            ttk.Label(inner, style='Panel.TLabel', text='Expansions').pack(anchor='w', pady=(12, 2))
            for key, name, detail, _ in MODES:
                r = ttk.Frame(inner, style='Panel.TFrame')
                r.pack(fill='x', anchor='w')
                ttk.Radiobutton(r, text=name, value=key, variable=self.v_mode, command=self.update_info).pack(side='left')
                ttk.Label(r, style='PanelMuted.TLabel', text='  ' + detail).pack(side='left')
            self.lbl_info = ttk.Label(inner, style='PanelMuted.TLabel', text='')
            self.lbl_info.pack(anchor='w', pady=(8, 0))

            ttk.Label(inner, style='Panel.TLabel', text='Seed (optional)').pack(anchor='w', pady=(12, 2))
            srow = ttk.Frame(inner, style='Panel.TFrame')
            srow.pack(fill='x')
            ent = ttk.Entry(srow, textvariable=self.v_seed, font=(self.fnt, 12))
            ent.pack(side='left', fill='x', expand=True)
            ttk.Button(srow, text='Load seed', command=self.load_seed).pack(side='left', padx=(8, 0))
            ttk.Label(inner, style='PanelMuted.TLabel',
                      text='A seed contains the game mode, settings AND question order. Leave it empty for a random quiz.').pack(anchor='w', pady=(4, 0))

            self.lbl_msg = tk.Label(f, text=message, bg=BG, fg=BAD, font=(self.fnt, 10), wraplength=700, justify='left')
            self.lbl_msg.pack(anchor='w', pady=(8, 0))
            ttk.Button(f, text='Start quiz', style='Accent.TButton', command=self.start).pack(anchor='w', pady=(6, 0))
            self.bind('<Return>', lambda e: self.start())
            self.update_info()

        def on_play_change(self):
            # switch the seconds box to a sensible default for the chosen game mode (only if the user hasn't customised it)
            cur, new = self.v_secs.get().strip(), self.v_play.get()
            other = 'list' if new == 'single' else 'single'
            if cur == str(PLAY_DEFAULT_SECS[other]):
                self.v_secs.set(str(PLAY_DEFAULT_SECS[new]))

        def update_info(self):
            mode = self.v_mode.get()
            n = len(available_categories(mode, self.v_topics.get()))
            self.lbl_info.config(text='%d question categories are available with this selection.' % n)

        def read_settings(self):
            try:
                count = int(self.v_count.get())
                secs = int(self.v_secs.get())
            except ValueError:
                raise ValueError('Number of questions and seconds must be whole numbers.')
            if not (1 <= count <= MAX_QUESTIONS):
                raise ValueError('Number of questions must be between 1 and %d.' % MAX_QUESTIONS)
            if not (MIN_SECONDS <= secs <= MAX_SECONDS):
                raise ValueError('Seconds per question must be between %d and %d.' % (MIN_SECONDS, MAX_SECONDS))
            return self.v_mode.get(), count, secs, self.v_play.get(), self.v_topics.get()

        def load_seed(self):
            try:
                mode, count, secs, _, play, topics = decode_seed(self.v_seed.get())
            except ValueError as e:
                self.lbl_msg.config(text=str(e), fg=BAD)
                return False
            self.v_mode.set(mode)
            self.v_play.set(play)
            self.v_topics.set(topics)
            self.v_count.set(str(count))
            self.v_secs.set(str(secs))
            self.update_info()
            self.lbl_msg.config(text='Seed loaded: %s, %d questions, %d s each, %s, %s.' % (
                dict((m[0], m[1]) for m in PLAY_MODES)[play], count, secs, dict((m[0], m[1]) for m in MODES)[mode],
                dict((m[0], m[1]) for m in TOPICS)[topics].lower()), fg=GOOD)
            return True

        def start(self):
            seed_text = self.v_seed.get().strip()
            try:
                if seed_text:
                    mode, count, secs, rng_seed, play, topics = decode_seed(seed_text)
                else:
                    mode, count, secs, play, topics = self.read_settings()
                    rng_seed = _random.SystemRandom().getrandbits(RNG_BITS)
            except ValueError as e:
                self.lbl_msg.config(text=str(e), fg=BAD)
                return
            self.settings = {'mode': mode, 'count': count, 'seconds': secs, 'play': play, 'topics': topics}
            self.begin_game(mode, count, secs, rng_seed, play, topics)

        # ------------------------------------------------------------ quiz screen
        def begin_game(self, mode, count, secs, rng_seed, play='single', topics='both'):
            self.mode, self.count, self.secs, self.rng_seed, self.play, self.topics = mode, count, secs, rng_seed, play, topics
            self.seed = encode_seed(mode, count, secs, rng_seed, play, topics)
            self.questions = make_questions(mode, count, rng_seed, topics)
            self.results = []
            self.qi = 0
            self.review_t = 0.0
            self.build_quiz()
            self.next_question()

        def total_score(self):
            return sum(len(r['found']) for r in self.results)

        def score_text(self):
            return ('Named: %d' if self.play == 'list' else 'Score: %d') % self.total_score()

        def build_quiz(self):
            self.clear()
            listing = self.play == 'list'
            f = ttk.Frame(self.container)
            f.pack(fill='both', expand=True, padx=34, pady=22)
            top = ttk.Frame(f)
            top.pack(fill='x')
            self.lbl_q = ttk.Label(top, text='', font=(self.fnt, 12, 'bold'))
            self.lbl_q.pack(side='left')
            self.lbl_score = ttk.Label(top, text='', font=(self.fnt, 12, 'bold'))
            self.lbl_score.pack(side='right')
            ttk.Label(f, style='Muted.TLabel', text='%s  |  Seed: %s' % (dict((m[0], m[1]) for m in PLAY_MODES)[self.play], self.seed)).pack(anchor='w')

            panel = ttk.Frame(f, style='Panel.TFrame')
            panel.pack(fill='x', pady=(16, 10))
            self.lbl_cat = tk.Label(panel, text='', bg=PANEL, fg=FG, font=(self.fnt, 22, 'bold'), wraplength=700, justify='left', anchor='w')
            self.lbl_cat.pack(fill='x', padx=22, pady=26)
            panel.bind('<Configure>', lambda e: self.lbl_cat.config(wraplength=max(200, e.width - 50)))

            trow = ttk.Frame(f)
            trow.pack(fill='x')
            self.lbl_time = tk.Label(trow, text='', bg=BG, fg=ACCENT, font=(self.fnt, 26, 'bold'), width=5, anchor='w')
            self.lbl_time.pack(side='left')
            self.bar = ttk.Progressbar(trow, style='Timer.Horizontal.TProgressbar', maximum=1000, mode='determinate')
            self.bar.pack(side='left', fill='x', expand=True, padx=(10, 0))

            erow = ttk.Frame(f)
            erow.pack(fill='x', pady=(14, 0))
            self.v_guess = tk.StringVar()
            self.entry = ttk.Entry(erow, textvariable=self.v_guess, font=(self.fnt, 16))
            self.entry.pack(side='left', fill='x', expand=True, ipady=6)
            self.btn_submit = ttk.Button(erow, text='Submit', command=self.submit)
            self.btn_submit.pack(side='left', padx=(8, 0))
            self.btn_skip = ttk.Button(erow, text='Done' if listing else 'Skip', command=self.skip)
            self.btn_skip.pack(side='left', padx=(8, 0))

            self.lbl_fb = tk.Label(f, text='', bg=BG, fg=FG, font=(self.fnt, 13, 'bold'), wraplength=720, justify='left', anchor='w')
            self.lbl_fb.pack(fill='x', pady=(12, 0))
            self.found_txt = None
            if listing:
                self.lbl_found = tk.Label(f, text='', bg=BG, fg=ACCENT, font=(self.fnt, 12, 'bold'), anchor='w')
                self.lbl_found.pack(fill='x', pady=(6, 2))
                fb = ttk.Frame(f)
                fb.pack(fill='both', expand=True)
                sb = ttk.Scrollbar(fb)
                sb.pack(side='right', fill='y')
                self.found_txt = tk.Text(fb, height=6, bg=PANEL, fg=FG, font=(self.fnt, 11), wrap='word', relief='flat', padx=12, pady=8,
                                         yscrollcommand=sb.set, cursor='arrow', state='disabled')
                self.found_txt.pack(fill='both', expand=True)
                sb.config(command=self.found_txt.yview)
            self.lbl_wrong = tk.Label(f, text='', bg=BG, fg=MUTED, font=(self.fnt, 10), wraplength=720, justify='left', anchor='w')
            self.lbl_wrong.pack(fill='x', pady=(4, 0))
            self.lbl_examples = tk.Label(f, text='', bg=BG, fg=MUTED, font=(self.fnt, 10), wraplength=720, justify='left', anchor='w')
            self.lbl_examples.pack(fill='x', pady=(4, 0))
            self.btn_next = ttk.Button(f, text='Next  ▶', style='Accent.TButton', command=self.advance)
            self.state = 'between'
            self.bind('<Return>', lambda e: self.on_enter())

        def on_enter(self):
            if self.state == 'asking':
                self.submit()
            elif self.state == 'review' and time.monotonic() - self.review_t > 0.8:   # debounce: don't skip the review by accident
                self.advance()

        def refresh_found(self):
            if self.found_txt is None:
                return
            total = len(answers_for(self.mode, self.cat_id))
            self.lbl_found.config(text='Found %d of %d' % (len(self.found), total))
            self.found_txt.config(state='normal')
            self.found_txt.delete('1.0', 'end')
            self.found_txt.insert('end', ', '.join(self.found))
            self.found_txt.see('end')
            self.found_txt.config(state='disabled')

        def next_question(self):
            if self.qi >= len(self.questions):
                self.show_results()
                return
            self.cat_id, self.label = self.questions[self.qi]
            self.found = []
            self.wrong = []
            self.lbl_q.config(text='Question %d / %d' % (self.qi + 1, len(self.questions)))
            self.lbl_score.config(text=self.score_text())
            self.lbl_cat.config(text=self.label)
            self.lbl_fb.config(text='', fg=FG)
            self.lbl_wrong.config(text='')
            self.lbl_examples.config(text='')
            self.btn_next.pack_forget()
            self.v_guess.set('')
            self.entry.config(state='normal')
            self.btn_submit.config(state='normal')
            self.btn_skip.config(state='normal')
            self.refresh_found()
            self.entry.focus_set()
            self.t0 = time.monotonic()
            self.state = 'asking'
            self.tick()

        def tick(self):
            if self.state != 'asking':
                return
            left = self.secs - (time.monotonic() - self.t0)
            if left <= 0:
                self.lbl_time.config(text='0.0')
                self.bar['value'] = 0
                self.finish('timeout')
                return
            self.lbl_time.config(text='%.1f' % left, fg=BAD if left <= 5 else ACCENT)
            self.bar['value'] = int(1000 * left / self.secs)
            self._after = self.after(50, self.tick)

        def submit(self):
            if self.state != 'asking':
                return
            guess = self.v_guess.get()
            if not norm(guess):
                return
            status, name = check_answer(self.mode, self.cat_id, guess)
            if status == 'ok':
                if self.play == 'single':
                    self.finish('correct', name)
                    return
                if name in self.found:
                    self.lbl_fb.config(text='↺  %s is already on your list' % name, fg=WARN)
                else:
                    self.found.append(name)
                    self.lbl_fb.config(text='✓  %s' % ((name + ' - ' + describe(self.cat_id, name)) if is_ma_cat(self.cat_id) else name), fg=GOOD)
                    self.lbl_score.config(text='Named: %d' % (self.total_score() + len(self.found)))
                    self.refresh_found()
                    if len(self.found) >= len(answers_for(self.mode, self.cat_id)):
                        self.finish('all')
                        return
                self.v_guess.set('')
                self.entry.focus_set()
                return
            if status == 'wrong':
                msg = "✗  %s doesn't fit this category" % name
            elif status == 'outside':
                msg = '✗  %s is not in the selected expansions' % name
            else:
                msg = '✗  No %s with that name' % ('milestone or award' if is_ma_cat(self.cat_id) else 'card')
            self.wrong.append(' '.join(guess.split()))
            self.lbl_fb.config(text=msg, fg=BAD)
            self.lbl_wrong.config(text='Wrong guesses: ' + ', '.join(self.wrong))
            self.v_guess.set('')
            self.entry.focus_set()

        def skip(self):
            if self.state == 'asking':
                self.finish('done' if self.play == 'list' else 'skip')

        def finish(self, reason, name=None):
            elapsed = min(self.secs, time.monotonic() - self.t0)
            self.state = 'review'
            self.review_t = time.monotonic()
            if getattr(self, '_after', None):
                try:
                    self.after_cancel(self._after)
                except Exception:
                    pass
            examples = answers_for(self.mode, self.cat_id)
            found = list(self.found) if self.play == 'list' else ([name] if name else [])
            self.results.append({'cat': self.label, 'found': found, 'possible': len(examples) if self.play == 'list' else 1,
                                 'time': elapsed, 'wrong': list(self.wrong), 'reason': reason, 'examples': examples})
            self.entry.config(state='disabled')
            self.btn_submit.config(state='disabled')
            self.btn_skip.config(state='disabled')
            self.lbl_score.config(text=self.score_text())
            last = self.qi >= len(self.questions) - 1
            if self.play == 'single' and reason == 'correct':
                extra = (' - ' + describe(self.cat_id, name)) if is_ma_cat(self.cat_id) else ''
                self.lbl_fb.config(text='✓  Correct!  %s%s   (%.1f s)' % (name, extra, elapsed), fg=GOOD)
                self.after(900, self.advance_if_review)
                return
            if self.play == 'single':
                shown = ', '.join(examples[:8]) + (' ...' if len(examples) > 8 else '')
                if is_ma_cat(self.cat_id):
                    shown = '; '.join('%s (%s)' % (x, describe(self.cat_id, x)) for x in examples[:5]) + (' ...' if len(examples) > 5 else '')
                self.lbl_fb.config(text="Time's up!" if reason == 'timeout' else 'Skipped.', fg=WARN)
                self.lbl_examples.config(text='%d answer%s fit%s: %s' % (len(examples), '' if len(examples) == 1 else 's', 's' if len(examples) == 1 else '', shown))
            else:
                n, total = len(found), len(examples)
                if reason == 'all':
                    self.lbl_fb.config(text='★  Perfect! You named all %d.' % total, fg=GOOD)
                else:
                    lead = "Time's up!" if reason == 'timeout' else 'Done!'
                    self.lbl_fb.config(text='%s  You named %d of %d (%d%%).' % (lead, n, total, round(100.0 * n / max(1, total))), fg=WARN if n < total else GOOD)
                    missed = [x for x in examples if x not in found]
                    shown = ', '.join(missed[:10]) + (' ... (%d more)' % (len(missed) - 10) if len(missed) > 10 else '')
                    self.lbl_examples.config(text='You missed: ' + shown)
            self.btn_next.config(text='See results' if last else 'Next  ▶')
            self.btn_next.pack(anchor='w', pady=(12, 0))
            self.btn_next.focus_set()

        def advance_if_review(self):
            if self.state == 'review' and not self.btn_next.winfo_ismapped():
                self.advance()

        def advance(self):
            if self.state != 'review':
                return
            self.state = 'between'
            self.qi += 1
            self.next_question()

        # ------------------------------------------------------------ results screen
        def show_results(self):
            self.clear()
            listing = self.play == 'list'
            f = ttk.Frame(self.container)
            f.pack(fill='both', expand=True, padx=34, pady=22)
            tk.Label(f, text='Results', bg=BG, fg=FG, font=(self.fnt, 26, 'bold')).pack(anchor='w')
            if listing:
                found = sum(len(r['found']) for r in self.results)
                possible = sum(r['possible'] for r in self.results)
                perfect = sum(1 for r in self.results if r['reason'] == 'all')
                tk.Label(f, text='%d named   (%d%% of all possible)' % (found, round(100.0 * found / max(1, possible))), bg=BG, fg=ACCENT, font=(self.fnt, 20, 'bold')).pack(anchor='w')
                sub = '%d of %d categories completed fully.' % (perfect, len(self.results))
            else:
                right = sum(1 for r in self.results if r['found'])
                total = len(self.results)
                avg = (sum(r['time'] for r in self.results if r['found']) / right) if right else 0
                tk.Label(f, text='%d / %d correct   (%d%%)' % (right, total, round(100.0 * right / max(1, total))), bg=BG, fg=ACCENT, font=(self.fnt, 20, 'bold')).pack(anchor='w')
                sub = 'Average answer time: %.1f s.' % avg if right else 'No correct answers this time.'
            ttk.Label(f, style='Muted.TLabel', text='%s     Seed: %s' % (sub, self.seed)).pack(anchor='w', pady=(0, 10))

            btns = ttk.Frame(f)
            btns.pack(side='bottom', fill='x', pady=(12, 0))
            ttk.Button(btns, text='Play this seed again', command=lambda: self.begin_game(self.mode, self.count, self.secs, self.rng_seed, self.play, self.topics)).pack(side='left')
            ttk.Button(btns, text='New quiz', style='Accent.TButton', command=self.show_setup).pack(side='left', padx=8)
            ttk.Button(btns, text='Copy seed', command=self.copy_seed).pack(side='left')
            self.lbl_copy = ttk.Label(btns, style='Muted.TLabel', text='')
            self.lbl_copy.pack(side='left', padx=8)

            box = ttk.Frame(f)
            box.pack(fill='both', expand=True)
            sb = ttk.Scrollbar(box)
            sb.pack(side='right', fill='y')
            txt = tk.Text(box, bg=PANEL, fg=FG, font=(self.fnt, 11), wrap='word', relief='flat', padx=14, pady=10, yscrollcommand=sb.set, cursor='arrow')
            txt.pack(fill='both', expand=True)
            sb.config(command=txt.yview)
            txt.tag_config('good', foreground=GOOD, font=(self.fnt, 11, 'bold'))
            txt.tag_config('part', foreground=WARN, font=(self.fnt, 11, 'bold'))
            txt.tag_config('bad', foreground=BAD, font=(self.fnt, 11, 'bold'))
            txt.tag_config('muted', foreground=MUTED)
            txt.tag_config('cat', font=(self.fnt, 11, 'bold'))
            for i, r in enumerate(self.results, 1):
                n, total = len(r['found']), r['possible']
                if listing:
                    mark, tag = ('✓ ', 'good') if n == total else (('◐ ', 'part') if n else ('✗ ', 'bad'))
                    txt.insert('end', mark, tag)
                    txt.insert('end', '%d. %s' % (i, r['cat']), 'cat')
                    txt.insert('end', '   %d / %d\n' % (n, total), 'muted')
                    if r['found']:
                        txt.insert('end', '     Named: %s\n' % ', '.join(r['found']), 'muted')
                    missed = [x for x in r['examples'] if x not in r['found']]
                    if missed:
                        shown = ', '.join(missed[:15]) + (' ... (%d more)' % (len(missed) - 15) if len(missed) > 15 else '')
                        txt.insert('end', '     Missed: %s\n' % shown, 'muted')
                else:
                    txt.insert('end', ('✓ ' if n else '✗ '), 'good' if n else 'bad')
                    txt.insert('end', '%d. %s\n' % (i, r['cat']), 'cat')
                    if n:
                        txt.insert('end', '     %s  (%.1f s)\n' % (r['found'][0], r['time']), 'muted')
                    else:
                        ex = r['examples']
                        shown = ', '.join(ex[:10]) + (' ... (%d total)' % len(ex) if len(ex) > 10 else '')
                        txt.insert('end', '     Missed. Examples: %s\n' % shown, 'muted')
                if r['wrong']:
                    txt.insert('end', '     Wrong guesses: %s\n' % ', '.join(r['wrong']), 'muted')
                txt.insert('end', '\n')
            txt.config(state='disabled')

        def copy_seed(self):
            self.clipboard_clear()
            self.clipboard_append(self.seed)
            self.lbl_copy.config(text='Copied %s' % self.seed)

    app = App()
    if mainloop:
        app.mainloop()
    return app


# =====================================================================================
#  Command line helpers
# =====================================================================================
def print_stats():
    for key, name, _, _ in MODES:
        cats = available_categories(key)
        print('=== %s: %d cards + %d milestones/awards, %d categories ===' % (name, len(pool_for(key)), len(ma_pool_for(key)), len(cats)))
        for cid, grp, label, _ in sorted(cats, key=lambda c: (c[1], c[0])):
            print('  [%-8s] %3d answers  %s' % (grp, len(answers_for(key, cid)), label))


def print_questions(seed):
    mode, count, secs, rng_seed, play, topics = decode_seed(seed)
    print('Seed %s -> %s, %s mode, %s, %d questions, %d s each' % (encode_seed(mode, count, secs, rng_seed, play, topics), mode, play, topics, count, secs))
    for i, (cid, label) in enumerate(make_questions(mode, count, rng_seed, topics), 1):
        print('%2d. %s   (%d answers fit)' % (i, label, len(answers_for(mode, cid))))


def selftest():
    assert norm('Nitrogen-Rich  Asteroid') == norm('nitrogen rich asteroid') == 'nitrogenrichasteroid'
    for mode in MODE_KEYS:
        for play in PLAY_KEYS:
            for topics in TOPIC_KEYS:
                s = encode_seed(mode, 17, 45, 123456789, play, topics)
                assert decode_seed(s) == (mode, 17, 45, 123456789, play, topics), s
                assert decode_seed(s.lower().replace('-', ' ')) == (mode, 17, 45, 123456789, play, topics)
    try:
        decode_seed('TMQ-0000-0000-0001')
        raise AssertionError('bad seed accepted')
    except ValueError:
        pass
    a = make_questions('official', 25, 42)
    assert a == make_questions('official', 25, 42) and len(set(c for c, _ in a)) == 25
    for key in MODE_KEYS:
        for topics in TOPIC_KEYS:
            qs = make_questions(key, 30, 7, topics)
            assert all((topics == 'both') or is_ma_cat(c) == (topics == 'ma') for c, _ in qs)
    assert check_answer('all', 'ma_map_hellas', 'tactician')[0] == 'ok'
    assert check_answer('all', 'ms_tags', 'spacefarer')[0] == 'ok' and check_answer('all', 'ms_tags', 'Mayor')[0] == 'wrong'
    for key in MODE_KEYS:
        for cid, grp, label, _ in available_categories(key):
            assert len(answers_for(key, cid)) >= MIN_ANSWERS
    st, nm = check_answer('official', 'corp_big', 'tHaRsIs-republic')
    print('selftest OK  (example check: %s %s)' % (st, nm))


# =====================================================================================
#  Embedded card database (zlib + base64 encoded JSON, generated from the game's source)
# =====================================================================================
_DB_BLOB = """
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
"""

#  Embedded milestone / award data (name, kind, description, maps, required expansion), from the same source
_MA_BLOB = """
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
"""


if __name__ == '__main__':
    if '--stats' in sys.argv:
        print_stats()
    elif '--questions' in sys.argv:
        print_questions(sys.argv[sys.argv.index('--questions') + 1])
    elif '--selftest' in sys.argv:
        selftest()
    else:
        try:
            run_gui()
        except ImportError as e:
            print('This quiz needs tkinter (%s). On Windows/macOS reinstall Python from python.org and keep "tcl/tk" ticked; on Linux install python3-tk.' % e)
            sys.exit(1)

