#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Terraforming Mars - Quiz
========================

A self-contained quiz game about Terraforming Mars cards, milestones, awards, global events and maps. Run it with:

    python terraforming_mars_quiz.py

Every question gives you a CATEGORY (for example "Prelude that grants production",
"Card with a 4 in its requirement", "Award based on tiles", "Milestone used on the Hellas map" or
"Negative global event that adds a delegate to the Reds party").
You have a limited number of seconds to type the name of anything that fits. Capitalisation,
spaces, dashes and punctuation don't matter ("t spacefarer", "Spacefarer" and "T. Spacefarer" are all fine).

Two game modes:
  * One answer per question - name any ONE fitting card before the timer runs out.
  * List as many as you can - name as many fitting cards as you can within the time window
    (the counter shows how many exist; your score is the number of distinct cards you name).

Third mode: Terraformle - a Wordle-style hunt for a hidden project card.

Hard mode: in "One answer per question" you get a single guess - a real card, milestone, award, event or map that does
not fit the category (or is outside the chosen expansions) ends the question as incorrect. In "List as many as you can"
every such wrong answer costs 5 seconds off the clock AND 1 point (net score can go below zero). Misspelled or unknown
names are always free. The map quiz's "identify the map" type always gives one guess per round.

Settings (set on the first screen):
  * game mode, and hard mode on/off
  * number of questions
  * seconds per question
  * question topics: any mix of cards, milestones & awards, global events (Turmoil: current event only) and maps
  * expansions: Base (base + Corporate Era), Official (Base + Prelude 1 & 2, Venus Next,
    Colonies, Turmoil, Promo) or All (everything, including fan expansions)
    For milestones & awards AND maps: Base = Tharsis / Hellas / Elysium; Official = the 7 official boards (adds Utopia
    Planitia, Vastitas Borealis, Terra Cimmeria and Amazonis Planitia) plus the Venus, Colonies and Turmoil milestones /
    awards; All adds Arabia Terra, Hollandia, the fan-made Vastitas Borealis / Terra Cimmeria / Amazonis Planitia boards,
    Ares, Moon, Pathfinders, Underworld and the "modular" random-selection extras.
    Global events only exist with Turmoil: Official has the Turmoil ones (the Venus / Colonies ones only when those
    are on too); All adds the Pathfinders, Underworld and Community ones. Only an event's CURRENT half counts: its name,
    what it does, and the party that receives a delegate when it becomes the current event.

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
import collections
import json
import math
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
EXP_IGNORED = {'base', 'corpera', 'prelude', 'prelude2', 'promo'}          # do not count as "an expansion you need"
EXP_ORDER = ['venus', 'colonies', 'turmoil', 'ares', 'moon', 'pathfinders', 'underworld', 'community', 'starwars']


def needed_expansions(c):
    """Expansions (besides Prelude / Promo / Corporate Era) a card needs: the one it comes from plus any it references."""
    t = txt(c)
    s = set()
    if c['module'] not in EXP_IGNORED:
        s.add(c['module'])
    if re.search(r'\bvenus\b', re.sub(r'venus(,| tags?)', '', t)) or any('venus' in r or r.get('tag') == 'venus' for r in reqs(c)):
        s.add('venus')
    if re.search(r'\bcolon(y|ies)\b|trade fleet|\btrades?\b|colony tile', t):
        s.add('colonies')
    if re.search(r'delegate|\bparty\b|(?<!planetary )\binfluence|turmoil|\bruling\b|chairman|party leader', t) or any('party' in r or 'partyLeader' in r for r in reqs(c)):
        s.add('turmoil')
    if 'moon' in c['tags'] or re.search(r'\bmoon\b|(habitat|mining|logistics?) (rate|tile)|(mine|road) tile', t):
        s.add('moon')
    if re.search(r'\bhazard|\bares\b|adjacency', t):
        s.add('ares')
    if 'crime' in c['tags'] or re.search(r'excavat|corruption|underground|\bidentif|\bcrime\b', t):
        s.add('underworld')
    if 'mars' in c['tags'] or 'clone' in c['tags'] or re.search(r'planetary (track|tag)|(venus|earth|mars|jovian|moon) track', t):
        s.add('pathfinders')
    return s


def text_part(c, kind):
    """What the card prints after 'Effect:' / 'Action:' (lower case)."""
    parts = re.split(r'(action:|effect:)', txt(c))
    return ' '.join(parts[i + 1] for i in range(1, len(parts), 2) if parts[i] == kind)


TRIGGER_RX = r'\b(when|each time|every time|whenever|after you|for every)\b'
CARDRES_RX = r'(microbe|animal|floater|science|data|asteroid|fighter|camp|graphene|disease|journalism|resource|venusian habitat|clone trooper|specialized robot|preservation)'


def effect_trigger(c, rx):
    e = text_part(c, 'effect:')
    return bool(re.search(TRIGGER_RX, e) and re.search(rx, e))


def trigger_gain(c):
    return effect_trigger(c, r'\b(gain|receive|draw)\b|\badd (a|an|\d+|one|two|three|x) [^.]{0,30}(to|on|here)|\bincrease your [^.]{0,20}production')


def action_spends(c, rx):
    return bool(c.get('action')) and bool(re.search(rx, text_part(c, 'action:')))


def vp_per_resource(c, per):
    v = c.get('vp')
    return isinstance(v, dict) and 'resourcesHere' in v and 'each' not in v and v.get('per') == per



MODE_AWARE = set()      # category ids whose predicate also gets the set of enabled modules (or None = all)
EXP_NAMES = {'venus': 'Venus Next', 'colonies': 'Colonies', 'turmoil': 'Turmoil', 'ares': 'Ares', 'moon': 'Moon', 'pathfinders': 'Pathfinders',
             'underworld': 'Underworld', 'community': 'Community', 'starwars': 'Star Wars'}


def needs_in_mode(c, mods):
    """The expansions a card needs, or None when it needs one that is not part of the chosen game mode."""
    n = needed_expansions(c)
    return n if mods is None or all(x in mods for x in n) else None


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
    # expansions: what a card comes from / needs (Prelude and Promo never count as a needed expansion)
    def addm(i, g, label, pred):
        MODE_AWARE.add(i)
        C.append((i, g, label, pred))
    addm('exp2', 'exp', 'Card that requires 2 or more expansions (Prelude and Promo do not count as an expansion)',
         lambda c, mods: len(needs_in_mode(c, mods) or ()) >= 2)
    for i, a in enumerate(EXP_ORDER):
        for b in EXP_ORDER[i + 1:]:
            addm(f'exp_{a}_{b}', 'exp', f'Card that requires both {EXP_NAMES[a]} and {EXP_NAMES[b]}',
                 lambda c, mods, a=a, b=b: {a, b} <= (needs_in_mode(c, mods) or set()))
    add('promo_project', 'exp', 'Promo project card (the only expansion question that asks for project cards directly)',
        lambda c: P(c) and c['module'] == 'promo')
    for m, nm in (('base', 'the base game'), ('corpera', 'Corporate Era'), ('prelude', 'Prelude'), ('prelude2', 'Prelude 2'), ('venus', 'Venus Next'),
                  ('colonies', 'Colonies'), ('turmoil', 'Turmoil'), ('promo', 'the Promo cards'), ('moon', 'the Moon expansion'),
                  ('pathfinders', 'Pathfinders'), ('underworld', 'Underworld'), ('community', 'the Community cards')):
        add(f'corp_mod_{m}', 'corpmod', f'Corporation from {nm}', lambda c, m=m: K(c) and c['module'] == m)
        add(f'pre_mod_{m}', 'premod', f'Prelude from {nm}', lambda c, m=m: R(c) and c['module'] == m)
    # victory points per resource on the card
    add('vp_per1', 'vp', 'Card worth 1 VP per resource on it', lambda c: isinstance(c['vp'], dict) and 'resourcesHere' in c['vp'] and 'each' not in c['vp'] and 'per' not in c['vp'])
    add('vp_per2', 'vp', 'Card worth 1 VP per 2 resources on it', lambda c: vp_per_resource(c, 2))
    add('vp_per3', 'vp', 'Card worth 1 VP per 3 resources on it', lambda c: vp_per_resource(c, 3))
    # effects that pay out when something else happens
    add('trig_gain', 'trigger', 'Card with an effect that gives you resources, cards or production when something happens', trigger_gain)
    add('trig_mc', 'trigger', 'Card with an effect that gives you M€ when something happens', lambda c: effect_trigger(c, r'\bgain (\d+|x|an?) ?m€|\bgain m€|\d+ ?m€ (per|for)'))
    add('trig_std', 'trigger', 'Card with an effect that gives you steel, titanium, plants, energy or heat when something happens',
        lambda c: effect_trigger(c, r'\bgain (\d+|an?|one|two|three) (steel|titanium|plants?|energy|heat)'))
    add('trig_cardres', 'trigger', 'Card with an effect that adds resources to a card when something happens',
        lambda c: effect_trigger(c, r'\badd (a|an|\d+|one|two|three|x) [^.]{0,30}(to|on|here)|\badd (an?|\d+|one|two) ' + CARDRES_RX))
    add('trig_draw', 'trigger', 'Card with an effect that draws cards when something happens', lambda c: effect_trigger(c, r'\bdraw'))
    add('trig_prod', 'trigger', 'Card with an effect that increases your production when something happens', lambda c: effect_trigger(c, r'\bincrease your [^.]{0,20}production'))
    add('trig_any', 'trigger', 'Card that pays out when ANOTHER player (or any player) does something',
        lambda c: trigger_gain(c) and bool(re.search(r'\b(any player|anyone|any city|any ocean|opponent|another player|other player|any tile|any greenery|any event)\b', text_part(c, 'effect:'))))
    # actions that spend or remove resources
    add('act_spend', 'actspend', 'Active card whose action spends or removes resources to do something', lambda c: action_spends(c, r'\b(spend|remove|discard)\b'))
    add('act_energy', 'actspend', 'Active card whose action spends energy', lambda c: action_spends(c, r'spend (\d+|x|an?|one|two|three|all) energy'))
    add('act_heat', 'actspend', 'Active card whose action spends heat', lambda c: action_spends(c, r'spend (\d+|x|an?|one|two|three|all) heat'))
    add('act_plants', 'actspend', 'Active card whose action spends plants', lambda c: action_spends(c, r'spend (\d+|x|an?|one|two|three|all) plants?'))
    add('act_mc', 'actspend', 'Active card whose action spends M€', lambda c: action_spends(c, r'spend (\d+|x) ?m€'))
    add('act_sti', 'actspend', 'Active card whose action spends steel or titanium', lambda c: action_spends(c, r'spend (\d+|x|an?|one|two|three) (steel|titanium)'))
    add('act_self', 'actspend', 'Active card whose action spends or removes resources from itself',
        lambda c: action_spends(c, r'\b(spend|remove) (\d+|x|an?|one|two|three|all|up to \d+) [^.]{0,40}?(from|on|here)[^.]{0,12}(this card|here)|\b(spend|remove) (\d+|x|an?|one|two|three|all) ' + CARDRES_RX + r's?\b(?! from (any|another))'))
    add('act_other', 'actspend', 'Active card whose action removes resources from ANOTHER card or player',
        lambda c: action_spends(c, r'remove [^.]{0,40}from (any|another|an?y? other) (card|player)'))
    return C


# =====================================================================================
#  Milestones & awards
#  Each record: name, kind ('milestone'/'award'), desc, boards (maps that use it), compat (expansion needed or None), num
#  (first number in its description).  The traits below are hand-curated - edit them if you disagree!
# =====================================================================================
MA_BOARDS = [   # (key used in data, id slug, label) - the 7 official boards first, then the fan-made ones
    ('tharsis', 'tharsis', 'Tharsis'), ('hellas', 'hellas', 'Hellas'), ('elysium', 'elysium', 'Elysium'),
    ('utopia planitia', 'utopia', 'Utopia Planitia'), ('vastitas borealis', 'vastitas', 'Vastitas Borealis'),
    ('terra cimmeria', 'cimmeria', 'Terra Cimmeria'), ('amazonis planitia', 'amazonis_pl', 'Amazonis Planitia'),
    ('arabia terra', 'arabia', 'Arabia Terra'), ('vastitas borealis fan', 'vastitas_fan', 'Vastitas Borealis (fan)'),
    ('terra cimmeria fan', 'cimmeria_fan', 'Terra Cimmeria (fan)'), ('amazonis planitia fan', 'amazonis_fan', 'Amazonis Planitia (fan)')]
BASE_BOARDS = ('tharsis', 'hellas', 'elysium')
OFFICIAL_NEW_BOARDS = ('utopia planitia', 'vastitas borealis', 'terra cimmeria', 'amazonis planitia')   # the other 4 official boards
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
    if any(b in BASE_BOARDS for b in r['boards']):
        return 'base'
    if any(b in OFFICIAL_NEW_BOARDS for b in r['boards']):
        return 'officialmaps'                         # used on Utopia Planitia, Vastitas Borealis, Terra Cimmeria or Amazonis Planitia
    return 'maps' if r['boards'] else 'modular'      # fan-made maps only / only used in random "modular" selection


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
#  Global events  (only the CURRENT event matters: its name, the party that gets a delegate when it becomes current,
#  and what it does - the distant-event half is ignored).  Traits are hand-curated - edit them if you disagree!
# =====================================================================================
GE_PARTIES = ['Mars First', 'Scientists', 'Unity', 'Greens', 'Reds', 'Kelvinists']
# trait codes: tr = changes TR | mcgain = gives M€ | mclose = makes you lose / pay M€ | std = gives a standard resource other than M€
#   loseres = makes you lose a standard resource other than M€ | prod = changes production | up / down = raises / lowers a
#   global parameter | tiles = involves tiles on the board | cardres = resources on cards | draw = draws cards
#   cards = depends on cards you played / hold / discard | tracks = Pathfinders planetary tracks
GE_TRAITS = {
    'Jovian Tax Rights': 'prod std', 'Microgravity Health Problems': 'mclose', 'Cloud Societies': 'cardres',
    'Corrosive Rain': 'cardres draw', 'Venus Infrastructure': 'mcgain', 'Sponsored Projects': 'cardres draw',
    'Asteroid Mining': 'std', 'Generous Funding': 'mcgain tr', 'Successful Organisms': 'std', 'Productivity': 'std',
    'Homeworld Support': 'mcgain', 'Volcanic Eruptions': 'up prod', 'Diversity': 'mcgain', 'Improved Energy Templates': 'prod',
    'Interplanetary Trade': 'mcgain', 'Celebrity Leaders': 'mcgain cards', 'Spin-Off Products': 'mcgain', 'Election': 'tr tiles',
    'Aquifer Released by Public Council': 'up tiles std', 'Scientific Community': 'mcgain cards', 'Strong Society': 'mcgain tiles',
    'Global Dust Storm': 'mclose loseres', 'Eco Sabotage': 'loseres', 'Miners On Strike': 'loseres', 'Mud Slides': 'mclose tiles',
    'Revolution': 'tr', 'Riots': 'mclose tiles', 'Sabotage': 'prod std', 'Snow Cover': 'down draw', 'Pandemic': 'mclose',
    'War on Earth': 'tr', 'Paradigm Breakdown': 'mcgain cards', 'Dry Deserts': 'down tiles std', 'Red Influence': 'mclose tr prod',
    'Solarnet Shutdown': 'mclose cards', 'Solar Flare': 'mclose', 'Leadership Summit': 'draw', 'Balanced Development': 'mcgain',
    'Space Race to Mars': 'prod tiles std', 'Constant Struggle': 'mclose tracks', 'Tired Earth': 'loseres',
    'Magnetic Field Stimulation Delays': 'down', 'Communication Boom': 'mclose cardres', 'Lagging Regulation': 'mcgain',
    'Migration Underground': 'prod', 'Fair Trade Complaint': 'mclose draw cards', 'Seismic Predictions': 'mclose',
    'Media Stir': 'mclose tr',
}
GE_STD = {'Jovian Tax Rights': 'titanium', 'Asteroid Mining': 'titanium', 'Successful Organisms': 'plant', 'Productivity': 'steel',
          'Aquifer Released by Public Council': 'plant steel', 'Sabotage': 'steel', 'Space Race to Mars': 'energy',
          'Dry Deserts': 'titanium steel plant energy heat'}          # Dry Deserts: "1 standard resource per influence" (any)
GE_LOSE = {'Global Dust Storm': 'heat', 'Eco Sabotage': 'plant', 'Miners On Strike': 'titanium', 'Tired Earth': 'plant'}
GE_PARAMS = {'Volcanic Eruptions': 'temperature', 'Aquifer Released by Public Council': 'ocean', 'Snow Cover': 'temperature',
             'Dry Deserts': 'ocean', 'Magnetic Field Stimulation Delays': 'temperature oxygen'}
GE_TAGS = {
    'Venus Infrastructure': 'venus', 'Asteroid Mining': 'jovian', 'Homeworld Support': 'earth', 'Diversity': '',
    'Improved Energy Templates': 'power', 'Interplanetary Trade': 'space', 'Spin-Off Products': 'science', 'Election': 'building',
    'Global Dust Storm': 'building', 'Miners On Strike': 'jovian', 'Revolution': 'earth', 'Pandemic': 'building', 'Solar Flare': 'space',
    'Balanced Development': 'mars', 'Tired Earth': 'earth', 'Lagging Regulation': 'crime', 'Seismic Predictions': 'building',
}
GE_EXPANSIONS = [('colonies', 'Colonies'), ('venus', 'Venus Next'), ('pathfinders', 'Pathfinders'), ('underworld', 'Underworld'), ('community', 'Community')]


def ge_traits(r):
    return set(GE_TRAITS.get(r['name'], '').split())


def ge_needs(r):
    """Expansions besides Turmoil that this event needs."""
    need = set(r['compat'])
    if r['module'] != 'turmoil':
        need.add(r['module'])
    return need


def ge_in_mode(r, mods):
    return mods is None or (r['module'] in mods and all(c in mods for c in r['compat']))


def build_ge_categories(tag_names):
    C = []
    def add(i, g, label, pred): C.append((i, g, label, pred))
    T = lambda t: (lambda r: t in ge_traits(r))
    add('ge_neg', 'ge', 'Negative global event', lambda r: r['negative'])
    add('ge_pos', 'ge', 'Positive global event', lambda r: not r['negative'])
    add('ge_tr', 'ge', 'Global event involving terraform rating', T('tr'))
    add('ge_param', 'ge', 'Global event that changes a global parameter', lambda r: bool(ge_traits(r) & {'up', 'down'}))
    add('ge_param_up', 'ge', 'Global event that raises a global parameter', T('up'))
    add('ge_param_down', 'ge', 'Global event that lowers a global parameter', T('down'))
    for p in ('temperature', 'oxygen', 'ocean'):
        add(f'ge_param_{p}', 'ge', f'Global event that changes the {p}' if p != 'ocean' else 'Global event that places or removes an ocean',
            lambda r, p=p: p in GE_PARAMS.get(r['name'], '').split())
    add('ge_tracks', 'ge', 'Global event that raises Pathfinders planetary tracks', T('tracks'))
    add('ge_tiles', 'ge', 'Global event that involves tiles on the board', T('tiles'))
    add('ge_std', 'ge', 'Global event that grants a standard resource other than M€', T('std'))
    for res in ('titanium', 'steel', 'plant', 'energy'):
        add(f'ge_std_{res}', 'ge', f'Global event that can grant {res}', lambda r, res=res: res in GE_STD.get(r['name'], '').split())
    add('ge_mcgain', 'ge', 'Global event that gives you M€', T('mcgain'))
    add('ge_mclose', 'ge', 'Global event that makes you lose or pay M€', T('mclose'))
    add('ge_loseres', 'ge', 'Global event that makes you lose a standard resource other than M€', T('loseres'))
    add('ge_prod', 'ge', 'Global event that changes production', T('prod'))
    add('ge_draw', 'ge', 'Global event that draws cards', T('draw'))
    add('ge_cards', 'ge', 'Global event that depends on cards you have played, hold or discard', T('cards'))
    add('ge_cardres', 'ge', 'Global event that involves resources on cards', T('cardres'))
    add('ge_solo', 'ge', 'Global event with special solo-game rules', lambda r: 'solo' in r['desc'].lower())
    add('ge_nolimit', 'ge', 'Global event with a "no limit" in its text', lambda r: 'no limit' in r['desc'].lower())
    add('ge_max5', 'ge', 'Global event with a "max 5" in its text', lambda r: bool(re.search(r'max 5\b', r['desc'].lower())))
    add('ge_reduced', 'ge', 'Global event where influence reduces what you lose',
        lambda r: bool(re.search(r'reduced|prevents?|minus influence|except 3 \+ influence', r['desc'].lower())) and r['negative'])
    for p in GE_PARTIES:
        slug = p.lower().replace(' ', '_')
        add(f'ge_party_{slug}', 'gemeta', f'Global event that adds a delegate to the {p} party', lambda r, p=p: r['party'] == p)
        add(f'ge_negparty_{slug}', 'gemeta', f'Negative global event that adds a delegate to the {p} party', lambda r, p=p: r['negative'] and r['party'] == p)
        add(f'ge_posparty_{slug}', 'gemeta', f'Positive global event that adds a delegate to the {p} party', lambda r, p=p: (not r['negative']) and r['party'] == p)
    add('ge_exp', 'gemeta', 'Global event that needs an expansion besides Turmoil', lambda r: bool(ge_needs(r)))
    for key, label in GE_EXPANSIONS:
        add(f'ge_exp_{key}', 'gemeta', f'Global event that needs the {label} expansion', lambda r, key=key: key in ge_needs(r))
    add('ge_tag', 'gemeta', 'Global event that depends on tags', lambda r: r['name'] in GE_TAGS)
    for t in tag_names:
        add(f'ge_tag_{t}', 'gemeta', f'Global event that counts {t.title()} tags', lambda r, t=t: t in GE_TAGS.get(r['name'], '').split())
    return C

# =====================================================================================
#  Maps (Mars boards).  Board data comes from the open-source implementation: every space has a type (land / ocean /
#  cove / restricted / deflection zone), placement bonuses, a volcanic flag and (for a few) an M€ cost to place on.
#  The same expansion rule as milestones & awards applies: Base = Tharsis / Hellas / Elysium, Official = the 7 official
#  boards, Everything = + Arabia Terra, the fan-made boards and Hollandia.
# =====================================================================================
MAP_ALIASES = {      # extra things you may type for a map (the full name always works)
    'utopia planitia': ['utopia'], 'vastitas borealis': ['vastitas'], 'terra cimmeria': ['cimmeria'], 'amazonis planitia': ['amazonis'],
    'arabia terra': ['arabia'], 'vastitas borealis fan': ['vastitasfan', 'vastitasborealisfan'],
    'terra cimmeria fan': ['cimmeriafan', 'terracimmeriafan'], 'amazonis planitia fan': ['amazonisfan', 'amazonisplanitiafan'],
}
MAP_MODULES = {'base': {'base'}, 'official': {'base', 'official'}, 'all': None}


def map_aliases(r):
    out = {norm(r['name'])}
    out.update(MAP_ALIASES.get(r['key'], []))
    return out


def map_neighbours(m):
    """space id -> list of neighbouring spaces (hex grid, rows are offset like the printed board)."""
    pos = {(s['x'], s['y']): s for s in m['spaces']}
    mid = (len(m['rows']) - 1) / 2
    adj = {}
    for s in m['spaces']:
        x, y = s['x'], s['y']
        tl, tr, bl, br = [x, y - 1], [x, y - 1], [x, y + 1], [x, y + 1]
        if y < mid:
            bl[0] -= 1
            tr[0] += 1
        elif y == mid:
            br[0] += 1
            tr[0] += 1
        else:
            br[0] += 1
            tl[0] -= 1
        cs = [tl, tr, [x + 1, y], br, bl, [x - 1, y]]
        adj[s['id']] = [pos[tuple(c)] for c in cs if tuple(c) in pos]
    return adj


def map_profile(m):
    """Counts of everything the map categories talk about (computed once per map)."""
    if '_p' in m:
        return m['_p']
    sp = m['spaces']
    last = len(m['rows']) - 1
    mid = last // 2
    adj = map_neighbours(m)
    oc = [s for s in sp if s['t'] == 'ocean']
    isoc = lambda s: s['t'] == 'ocean'
    P = {'n': len(sp), 'oceans': len(oc), 'rows': len(m['rows'])}
    P['oc_above'] = sum(s['y'] < mid for s in oc)
    P['oc_below'] = sum(s['y'] > mid for s in oc)
    P['oc_eq'] = sum(s['y'] == mid for s in oc)
    P['oc_top'] = sum(s['y'] == 0 for s in oc)
    P['oc_bottom'] = sum(s['y'] == last for s in oc)
    P['oc_nobonus'] = sum(not s['b'] for s in oc)
    P['oc_rows'] = len({s['y'] for s in oc})
    for r in ('titanium', 'steel', 'plant', 'card', 'heat', 'energy', 'delegate'):
        P['sp_' + r] = sum(r in s['b'] for s in sp)
        P['tot_' + r] = sum(s['b'].count(r) for s in sp)
        P['oc_' + r] = sum(r in s['b'] for s in oc)
        P['vol_' + r] = sum(r in s['b'] and bool(s['v']) for s in sp)
        P['max_' + r] = max([s['b'].count(r) for s in sp] + [0])
    for r in ('ocean', 'temperature', 'colony', 'standard resource', 'microbe', 'animal', 'data', 'science', 'energy production'):
        P['has_' + r] = sum(r in s['b'] for s in sp)
    P['volc'] = sum(bool(s['v']) for s in sp)
    P['multitype'] = sum(len(set(s['b'])) >= 2 for s in sp)
    P['tritype'] = sum(len(set(s['b'])) >= 3 for s in sp)
    P['threeplus'] = sum(len(s['b']) >= 3 for s in sp)
    P['bonusless_land'] = sum((not s['b']) and s['t'] == 'land' for s in sp)
    P['bonus_total'] = sum(len(s['b']) for s in sp)
    P['cost'] = max([s.get('c', 0) for s in sp] + [0])
    P['n_cost'] = sum(bool(s.get('c')) for s in sp)
    P['coves'] = sum(s['t'] == 'cove' for s in sp)
    P['restricted'] = sum(s['t'] == 'restricted' for s in sp)
    P['deflection'] = sum(s['t'] == 'deflection' for s in sp)
    P['noctis'] = 1 if m['key'] == 'tharsis' else 0
    corners = [s for s in sp if s['y'] in (0, mid, last) and s['i'] in (0, m['rows'][s['y']] - 1)]
    P['corner_ocean'] = sum(isoc(s) for s in corners)
    P['corner_vol'] = sum(bool(s['v']) for s in corners)
    P['max_oc_nb'] = max(sum(isoc(a) for a in adj[s['id']]) for s in sp if s['t'] == 'land')
    P['land_3oc'] = sum(sum(isoc(a) for a in adj[s['id']]) >= 3 for s in sp if s['t'] == 'land')
    P['vol_next_oc'] = sum(any(isoc(a) for a in adj[s['id']]) for s in sp if s['v'])
    P['vol_pair'] = sum(bool(a['v']) for s in sp if s['v'] for a in adj[s['id']]) // 2
    P['ti_adj'] = any('titanium' in a['b'] for s in sp if 'titanium' in s['b'] for a in adj[s['id']])
    seen, sizes = set(), []
    for s in oc:                                 # separate groups of connected ocean spaces
        if s['id'] in seen:
            continue
        stack, n = [s], 0
        seen.add(s['id'])
        while stack:
            c = stack.pop()
            n += 1
            for a in adj[c['id']]:
                if isoc(a) and a['id'] not in seen:
                    seen.add(a['id'])
                    stack.append(a)
        sizes.append(n)
    P['oc_cluster'] = max(sizes)
    P['oc_groups'] = len(sizes)
    ids = set(b for r in load_ma() for b in r['boards'])
    P['has_ma'] = m['key'] in ids
    P['official'] = m['module'] in ('base', 'official')
    P['base'] = m['module'] == 'base'
    m['_p'] = P
    return P


def build_map_categories(tag_names=None):
    C, INFO = [], {}
    def add(i, g, label, pred, info=None):
        C.append((i, g, label, lambda m, pred=pred: bool(pred(map_profile(m)))))
        if info:
            INFO[i] = info
    pl = lambda n, w: '%d %s%s' % (n, w, '' if n == 1 else 's')
    for n in (5, 6, 8, 10):
        add(f'map_oc_above_{n}', 'mapoc', f'Map with {n} or more ocean spaces above the equator', lambda P, n=n: P['oc_above'] >= n,
            lambda P: '%d ocean spaces above the equator' % P['oc_above'])
    for n in (6, 7):
        add(f'map_oc_below_{n}', 'mapoc', f'Map with {n} or more ocean spaces below the equator', lambda P, n=n: P['oc_below'] >= n,
            lambda P: '%d ocean spaces below the equator' % P['oc_below'])
    add('map_oc_below_0', 'mapoc', 'Map with no ocean spaces below the equator', lambda P: P['oc_below'] == 0, lambda P: 'all its ocean spaces are on or above the equator')
    add('map_oc_more_above', 'mapoc', 'Map with more ocean spaces above the equator than below it', lambda P: P['oc_above'] > P['oc_below'],
        lambda P: '%d above vs %d below the equator' % (P['oc_above'], P['oc_below']))
    add('map_oc_more_below', 'mapoc', 'Map with more ocean spaces below the equator than above it', lambda P: P['oc_below'] > P['oc_above'],
        lambda P: '%d below vs %d above the equator' % (P['oc_below'], P['oc_above']))
    add('map_oc_eq_3', 'mapoc', 'Map with 3 or more ocean spaces on the equator row', lambda P: P['oc_eq'] >= 3, lambda P: '%d ocean spaces on the equator row' % P['oc_eq'])
    add('map_oc_eq_0', 'mapoc', 'Map with no ocean space on the equator row', lambda P: P['oc_eq'] == 0, lambda P: 'no ocean space on the equator row')
    add('map_oc_top_3', 'mapoc', 'Map with 3 or more ocean spaces in its top (north polar) row', lambda P: P['oc_top'] >= 3,
        lambda P: '%d ocean spaces in the top row' % P['oc_top'])
    add('map_oc_bottom_4', 'mapoc', 'Map with 4 or more ocean spaces in its bottom (south polar) row', lambda P: P['oc_bottom'] >= 4,
        lambda P: '%d ocean spaces in the bottom row' % P['oc_bottom'])
    add('map_oc_polar_0', 'mapoc', 'Map with no ocean spaces in either polar row', lambda P: P['oc_top'] + P['oc_bottom'] == 0,
        lambda P: 'no ocean spaces in the top or bottom row')
    add('map_oc_corner_4', 'mapoc', 'Map where at least 4 of the 6 corner spaces are oceans', lambda P: P['corner_ocean'] >= 4,
        lambda P: '%d of the 6 corner spaces are oceans' % P['corner_ocean'])
    add('map_oc_corner_0', 'mapoc', 'Map where none of the 6 corner spaces is an ocean', lambda P: P['corner_ocean'] == 0,
        lambda P: 'no ocean in any of the 6 corner spaces')
    add('map_oc_cluster_10', 'mapoc', 'Map with a group of 10 or more connected ocean spaces', lambda P: P['oc_cluster'] >= 10,
        lambda P: 'its biggest connected ocean group has %d spaces' % P['oc_cluster'])
    add('map_oc_cluster_4', 'mapoc', 'Map where no group of connected ocean spaces is larger than 4', lambda P: P['oc_cluster'] <= 4,
        lambda P: 'its biggest connected ocean group has %d spaces' % P['oc_cluster'])
    add('map_oc_groups_5', 'mapoc', 'Map where the ocean spaces form 5 or more separate groups', lambda P: P['oc_groups'] >= 5,
        lambda P: 'oceans form %d separate groups' % P['oc_groups'])
    add('map_oc_groups_2', 'mapoc', 'Map where the ocean spaces form at most 2 separate groups', lambda P: P['oc_groups'] <= 2,
        lambda P: 'oceans form %s' % pl(P['oc_groups'], 'separate group'))
    add('map_oc_rows_8', 'mapoc', 'Map with ocean spaces in 8 or more different rows', lambda P: P['oc_rows'] >= 8, lambda P: 'oceans in %d different rows' % P['oc_rows'])
    add('map_oc_nobonus_4', 'mapoc', 'Map with 4 or more ocean spaces that give no placement bonus', lambda P: P['oc_nobonus'] >= 4,
        lambda P: '%d ocean spaces without a bonus' % P['oc_nobonus'])
    add('map_oc_titanium', 'mapoc', 'Map with titanium on an ocean space', lambda P: P['oc_titanium'] >= 1, lambda P: '%s with titanium' % pl(P['oc_titanium'], 'ocean space'))
    add('map_oc_titanium_2', 'mapoc', 'Map with 2 or more ocean spaces that give titanium', lambda P: P['oc_titanium'] >= 2, lambda P: '%d ocean spaces with titanium' % P['oc_titanium'])
    add('map_oc_steel', 'mapoc', 'Map with steel on an ocean space', lambda P: P['oc_steel'] >= 1, lambda P: '%s with steel' % pl(P['oc_steel'], 'ocean space'))
    add('map_oc_heat', 'mapoc', 'Map with heat on an ocean space', lambda P: P['oc_heat'] >= 1, lambda P: '%s with heat' % pl(P['oc_heat'], 'ocean space'))
    add('map_oc_card', 'mapoc', 'Map with 2 or more ocean spaces that draw a card', lambda P: P['oc_card'] >= 2, lambda P: '%d ocean spaces that draw a card' % P['oc_card'])
    add('map_oc_plant_8', 'mapoc', 'Map with 8 or more ocean spaces that give plants', lambda P: P['oc_plant'] >= 8, lambda P: '%d ocean spaces with plants' % P['oc_plant'])
    add('map_oc_more_12', 'mapoc', 'Map with more than 12 ocean spaces', lambda P: P['oceans'] > 12, lambda P: '%d ocean spaces' % P['oceans'])

    add('map_ti_sp_6', 'mapres', 'Map with 6 or more spaces that give titanium', lambda P: P['sp_titanium'] >= 6, lambda P: '%d spaces give titanium' % P['sp_titanium'])
    add('map_ti_sp_3', 'mapres', 'Map with at most 3 spaces that give titanium', lambda P: P['sp_titanium'] <= 3, lambda P: '%d spaces give titanium' % P['sp_titanium'])
    add('map_ti_tot_8', 'mapres', 'Map with 8 or more titanium in its placement bonuses combined', lambda P: P['tot_titanium'] >= 8, lambda P: '%d titanium in total' % P['tot_titanium'])
    add('map_steel_sp_12', 'mapres', 'Map with 12 or more spaces that give steel', lambda P: P['sp_steel'] >= 12, lambda P: '%d spaces give steel' % P['sp_steel'])
    add('map_steel_sp_6', 'mapres', 'Map with at most 6 spaces that give steel', lambda P: P['sp_steel'] <= 6, lambda P: '%d spaces give steel' % P['sp_steel'])
    add('map_steel_tot_17', 'mapres', 'Map with 17 or more steel in its placement bonuses combined', lambda P: P['tot_steel'] >= 17, lambda P: '%d steel in total' % P['tot_steel'])
    add('map_steel_max3', 'mapres', 'Map with a single space that gives 3 steel', lambda P: P['max_steel'] >= 3, lambda P: 'a space that gives %d steel' % P['max_steel'])
    add('map_plant_sp_25', 'mapres', 'Map with 25 or more spaces that give plants', lambda P: P['sp_plant'] >= 25, lambda P: '%d spaces give plants' % P['sp_plant'])
    add('map_plant_sp_20', 'mapres', 'Map with at most 20 spaces that give plants', lambda P: P['sp_plant'] <= 20, lambda P: '%d spaces give plants' % P['sp_plant'])
    add('map_plant_tot_36', 'mapres', 'Map with 36 or more plants in its placement bonuses combined', lambda P: P['tot_plant'] >= 36, lambda P: '%d plants in total' % P['tot_plant'])
    add('map_plant_max3', 'mapres', 'Map with a single space that gives 3 plants', lambda P: P['max_plant'] >= 3, lambda P: 'a space that gives %d plants' % P['max_plant'])
    add('map_card_sp_7', 'mapres', 'Map with 7 or more spaces that draw a card', lambda P: P['sp_card'] >= 7, lambda P: '%d spaces draw a card' % P['sp_card'])
    add('map_card_max3', 'mapres', 'Map with a single space that draws 3 cards', lambda P: P['max_card'] >= 3, lambda P: 'a space that draws %d cards' % P['max_card'])
    add('map_card_max1', 'mapres', 'Map where no space draws more than 1 card', lambda P: P['max_card'] <= 1, lambda P: 'no space draws more than 1 card')
    add('map_heat_any', 'mapres', 'Map with a space that gives heat', lambda P: P['sp_heat'] >= 1, lambda P: '%s give heat' % pl(P['sp_heat'], 'space'))
    add('map_heat_tot_10', 'mapres', 'Map with 10 or more heat in its placement bonuses combined', lambda P: P['tot_heat'] >= 10, lambda P: '%d heat in total' % P['tot_heat'])
    add('map_heat_max3', 'mapres', 'Map with a single space that gives 3 heat', lambda P: P['max_heat'] >= 3, lambda P: 'a space that gives %d heat' % P['max_heat'])
    add('map_energy_any', 'mapres', 'Map with a space that gives energy', lambda P: P['sp_energy'] >= 1, lambda P: '%s give energy' % pl(P['sp_energy'], 'space'))
    add('map_energy_max3', 'mapres', 'Map with a single space that gives 3 energy', lambda P: P['max_energy'] >= 3, lambda P: 'a space that gives %d energy' % P['max_energy'])
    add('map_multi_3', 'mapres', 'Map with 3 or more single spaces that give at least two different types of placement bonus', lambda P: P['multitype'] >= 3,
        lambda P: '%d spaces with 2+ different bonus types' % P['multitype'])
    add('map_multi_5', 'mapres', 'Map with 5 or more single spaces that give at least two different types of placement bonus', lambda P: P['multitype'] >= 5,
        lambda P: '%d spaces with 2+ different bonus types' % P['multitype'])
    add('map_multi_7', 'mapres', 'Map with 7 or more single spaces that give at least two different types of placement bonus', lambda P: P['multitype'] >= 7,
        lambda P: '%d spaces with 2+ different bonus types' % P['multitype'])
    add('map_tri', 'mapres', 'Map with a space that gives three different types of placement bonus', lambda P: P['tritype'] >= 1,
        lambda P: '%s with 3 different bonus types' % pl(P['tritype'], 'space'))
    add('map_three_3', 'mapres', 'Map with 3 or more spaces that give 3 or more bonuses each', lambda P: P['threeplus'] >= 3, lambda P: '%d spaces with 3+ bonuses' % P['threeplus'])
    add('map_three_0', 'mapres', 'Map where no space gives 3 or more bonuses', lambda P: P['threeplus'] == 0, lambda P: 'no space gives 3 or more bonuses')
    add('map_bonus_66', 'mapres', 'Map with 66 or more individual placement bonuses in total', lambda P: P['bonus_total'] >= 66, lambda P: '%d placement bonuses in total' % P['bonus_total'])
    add('map_bare_19', 'mapres', 'Map with 19 or more land spaces without any placement bonus', lambda P: P['bonusless_land'] >= 19, lambda P: '%d bonus-free land spaces' % P['bonusless_land'])

    add('map_cost', 'maptile', 'Map with a tile that removes M€ when you place on it', lambda P: P['cost'] > 0, lambda P: 'a space costs %d M€ to place on' % P['cost'])
    add('map_cost_5', 'maptile', 'Map with a tile that costs 5 M€ or more to place on', lambda P: P['cost'] >= 5, lambda P: 'a space costs %d M€ to place on' % P['cost'])
    add('map_ocean_bonus', 'maptile', 'Map with a land tile that gives you an ocean', lambda P: P['has_ocean'] >= 1, lambda P: 'a land space that places an ocean')
    add('map_temp_bonus', 'maptile', 'Map with a tile that raises the temperature when you place on it', lambda P: P['has_temperature'] >= 1, lambda P: 'a space that raises the temperature')
    add('map_colony_bonus', 'maptile', 'Map with a tile that gives you a colony', lambda P: P['has_colony'] >= 1, lambda P: 'a space that gives a colony')
    add('map_delegate', 'maptile', 'Map with a tile that gives you a delegate', lambda P: P['sp_delegate'] >= 1, lambda P: '%s give a delegate' % pl(P['sp_delegate'], 'space'))
    add('map_delegate_3', 'maptile', 'Map with 3 or more tiles that give a delegate', lambda P: P['sp_delegate'] >= 3, lambda P: '%d spaces give a delegate' % P['sp_delegate'])
    add('map_stdres', 'maptile', 'Map with a tile that gives a standard resource of your choice', lambda P: P['has_standard resource'] >= 1,
        lambda P: '%s give a standard resource of your choice' % pl(P['has_standard resource'], 'space'))
    add('map_microbe', 'maptile', 'Map with a tile that gives microbes', lambda P: P['has_microbe'] >= 1, lambda P: '%s give microbes' % pl(P['has_microbe'], 'space'))
    add('map_animal', 'maptile', 'Map with a tile that gives animals', lambda P: P['has_animal'] >= 1, lambda P: '%s give animals' % pl(P['has_animal'], 'space'))
    add('map_science', 'maptile', 'Map with a tile that gives data or science resources', lambda P: P['has_data'] + P['has_science'] >= 1, lambda P: 'spaces that give data / science')
    add('map_energyprod', 'maptile', 'Map with a tile that gives energy production', lambda P: P['has_energy production'] >= 1, lambda P: 'a space that gives energy production')
    add('map_cove', 'maptile', 'Map with cove spaces', lambda P: P['coves'] >= 1, lambda P: '%s' % pl(P['coves'], 'cove space'))
    add('map_restricted', 'maptile', 'Map with a restricted space nobody can build on', lambda P: P['restricted'] >= 1, lambda P: 'a restricted space')
    add('map_deflection', 'maptile', 'Map with asteroid deflection zones', lambda P: P['deflection'] >= 1, lambda P: '%s' % pl(P['deflection'], 'deflection zone'))
    add('map_noctis', 'maptile', 'Map with a space reserved for Noctis City', lambda P: P['noctis'] >= 1, lambda P: 'Noctis City has a reserved space')
    add('map_bigger', 'maptile', 'Map that is bigger than the usual 61-space board', lambda P: P['n'] > 61, lambda P: '%d spaces in %d rows' % (P['n'], P['rows']))

    add('map_vol_any', 'maplay', 'Map with volcanic spaces', lambda P: P['volc'] >= 1, lambda P: '%s' % pl(P['volc'], 'volcanic space'))
    add('map_vol_0', 'maplay', 'Map with no volcanic spaces', lambda P: P['volc'] == 0, lambda P: 'no volcanic spaces')
    add('map_vol_5', 'maplay', 'Map with 5 or more volcanic spaces', lambda P: P['volc'] >= 5, lambda P: '%d volcanic spaces' % P['volc'])
    add('map_vol_ti', 'maplay', 'Map with a volcanic space that gives titanium', lambda P: P['vol_titanium'] >= 1, lambda P: '%s with titanium' % pl(P['vol_titanium'], 'volcanic space'))
    add('map_vol_ti_3', 'maplay', 'Map with 3 or more volcanic spaces that give titanium', lambda P: P['vol_titanium'] >= 3, lambda P: '%d volcanic spaces with titanium' % P['vol_titanium'])
    add('map_vol_steel', 'maplay', 'Map with 2 or more volcanic spaces that give steel', lambda P: P['vol_steel'] >= 2, lambda P: '%d volcanic spaces with steel' % P['vol_steel'])
    add('map_vol_plant', 'maplay', 'Map with a volcanic space that gives plants', lambda P: P['vol_plant'] >= 1, lambda P: '%s with plants' % pl(P['vol_plant'], 'volcanic space'))
    add('map_vol_card', 'maplay', 'Map with 2 or more volcanic spaces that draw a card', lambda P: P['vol_card'] >= 2, lambda P: '%d volcanic spaces that draw a card' % P['vol_card'])
    add('map_vol_oc', 'maplay', 'Map with a volcanic space next to an ocean space', lambda P: P['vol_next_oc'] >= 1, lambda P: '%s next to an ocean' % pl(P['vol_next_oc'], 'volcanic space'))
    add('map_vol_pair', 'maplay', 'Map with two volcanic spaces next to each other', lambda P: P['vol_pair'] >= 1, lambda P: '%s of adjacent volcanic spaces' % pl(P['vol_pair'], 'pair'))
    add('map_vol_corner', 'maplay', 'Map with a volcanic corner space', lambda P: P['corner_vol'] >= 1, lambda P: '%d of the 6 corner spaces %s volcanic' % (P['corner_vol'], 'is' if P['corner_vol'] == 1 else 'are'))
    add('map_nb_4', 'maplay', 'Map with a land space that touches 4 ocean spaces', lambda P: P['max_oc_nb'] >= 4, lambda P: 'a land space touches %d ocean spaces' % P['max_oc_nb'])
    add('map_nb_2', 'maplay', 'Map where no land space touches more than 2 ocean spaces', lambda P: P['max_oc_nb'] <= 2, lambda P: 'no land space touches more than %d ocean spaces' % P['max_oc_nb'])
    add('map_nb_3x4', 'maplay', 'Map with 4 or more land spaces that touch 3 or more ocean spaces', lambda P: P['land_3oc'] >= 4, lambda P: '%d land spaces touch 3+ ocean spaces' % P['land_3oc'])
    add('map_ti_apart', 'maplay', 'Map where no two titanium spaces touch each other', lambda P: not P['ti_adj'], lambda P: 'no two titanium spaces touch')

    add('map_official', 'mapmeta', 'Official map (not fan-made)', lambda P: P['official'], lambda P: 'an official board')
    add('map_fan', 'mapmeta', 'Fan-made or unofficial map', lambda P: not P['official'], lambda P: 'not an official board')
    add('map_base', 'mapmeta', 'Map from the base game', lambda P: P['base'], lambda P: 'a base-game board')
    add('map_notbase', 'mapmeta', 'Map that is not in the base game', lambda P: not P['base'], lambda P: 'not a base-game board')
    add('map_no_ma', 'mapmeta', 'Map without any milestones or awards of its own', lambda P: not P['has_ma'], lambda P: 'has no milestones or awards of its own')
    return C, INFO


# =====================================================================================
#  Map quiz (fourth game mode): identify a map from a few of its spaces, or rebuild a whole map from memory.
#  The official Amazonis Planitia board (91 spaces) is left out for now because of its odd size.
# =====================================================================================
MAPQ_EXCLUDED = ('amazonis planitia',)
MAPQ_MAX_TILES = 14          # identify mode: how many spaces are shown (1..14)
MAPQ_RECREATE = 15           # value stored in the seed's 4-bit "tiles" field for the rebuild mode
MAPQ_WEIGHTS = (('oceans', 0.35), ('volcanic', 0.15), ('bonuses', 0.50))
MAPQ_BONUS_NAMES = {'titanium': 'Titanium', 'steel': 'Steel', 'plant': 'Plant', 'card': 'Card', 'heat': 'Heat', 'energy': 'Energy',
                    'delegate': 'Delegate', 'ocean': 'Place an ocean', 'temperature': 'Raise temperature', 'colony': 'Colony', 'standard resource': 'Any standard resource',
                    'microbe': 'Microbe', 'animal': 'Animal', 'data': 'Data', 'science': 'Science', 'energy production': 'Energy production'}


HEX_FILL = {'land': '#7a5a48', 'ocean': '#2b6ea8', 'cove': '#4f7f86', 'restricted': '#3a3a3a', 'deflection': '#5b4570'}
BONUS_STYLE = {      # bonus -> (fill colour, 2-letter label, text colour) for the map quiz drawings
    'titanium': ('#30343c', 'Ti', '#e6e9ef'), 'steel': ('#a0693d', 'St', '#ffffff'), 'plant': ('#3f9d4f', 'Pl', '#ffffff'),
    'card': ('#eceff3', 'Cd', '#1a1d24'), 'heat': ('#d9534f', 'He', '#ffffff'), 'energy': ('#8e5bd0', 'En', '#ffffff'),
    'delegate': ('#d4a72c', 'De', '#1a1d24'), 'ocean': ('#4aa3df', 'Oc', '#ffffff'), 'temperature': ('#e07b39', 'Te', '#ffffff'),
    'colony': ('#b8c0cc', 'Co', '#1a1d24'), 'standard resource': ('#c58bd6', 'Sr', '#1a1d24'), 'microbe': ('#7cb342', 'Mi', '#1a1d24'),
    'animal': ('#8d6e63', 'An', '#ffffff'), 'data': ('#26a69a', 'Da', '#ffffff'), 'science': ('#f0f0f0', 'Sc', '#1a1d24'),
    'energy production': ('#6a3fb0', 'E+', '#ffffff')}


def mapq_recreate_map(mode, rng_seed):
    pool = mapq_pool(mode)
    return pool[RNG(rng_seed).below(len(pool))]['name']


def mapq_pool(mode):
    return [m for m in map_pool_for(mode) if m['key'] not in MAPQ_EXCLUDED]


def mapq_bonus_kinds():
    """Every placement bonus used by a map that can appear in a map quiz (the rebuild palette)."""
    kinds = set(b for m in load_maps() if m['key'] not in MAPQ_EXCLUDED for s in m['spaces'] for b in s['b'])
    return [k for k in MAPQ_BONUS_NAMES if k in kinds]


def space_sig(s):
    return (s['t'] == 'ocean', bool(s['v']), tuple(sorted(s['b'])))


def mapq_informative(s):
    return s['t'] == 'ocean' or bool(s['v']) or bool(s['b'])


def mapq_rounds(mode, count, rng_seed, tiles):
    """[(map name, [space indexes shown])] - a map is not repeated until every map has been used."""
    pool = mapq_pool(mode)
    rng = RNG(rng_seed)
    left, out = [], []
    for _ in range(count):
        if not left:
            left = list(range(len(pool)))
        m = pool[left.pop(rng.below(len(left)))]
        idx = [i for i, s in enumerate(m['spaces']) if mapq_informative(s)]
        chosen = []
        for _ in range(min(tiles, len(idx))):
            chosen.append(idx.pop(rng.below(len(idx))))
        out.append((m['name'], sorted(chosen)))
    return out


def mapq_consistent(m, name, shown):
    """Does map m show the same thing as the true map `name` on every shown space?"""
    truth = [x for x in load_maps() if x['name'] == name][0]
    return len(m['spaces']) == len(truth['spaces']) and all(space_sig(m['spaces'][i]) == space_sig(truth['spaces'][i]) for i in shown)


def mapq_check(mode, name, shown, guess):
    """('ok', map) | ('alt', map) another map that shows the same on every shown space | ('wrong', map) | ('outside', map) | ('unknown', None)."""
    g = norm(guess)
    if not g:
        return ('unknown', None)
    pool = mapq_pool(mode)
    for m in pool:
        if g in map_aliases(m):
            if m['name'] == name:
                return ('ok', m['name'])
            return ('alt' if mapq_consistent(m, name, shown) else 'wrong', m['name'])
    for m in load_maps():
        if g in map_aliases(m):
            return ('outside', m['name'])
    return ('unknown', None)


def mapq_alternatives(mode, name, shown):
    return [m['name'] for m in mapq_pool(mode) if m['name'] != name and mapq_consistent(m, name, shown)]


def mapq_score(m, guess):
    """Accuracy of a rebuilt map.  guess[i] = {'oc': bool, 'v': bool, 'b': [bonus names]} for every space of the map.
    Each part is a Jaccard score over its items (ocean spaces, volcanic spaces, placement bonuses), so an empty board scores 0.
    Returns {'oceans': 0..1, 'volcanic': 0..1, 'bonuses': 0..1, 'total': 0..1, 'wrong': [space indexes that differ]}."""
    sp = m['spaces']
    def jac(a, b):
        u = len(a | b)
        return 1.0 if u == 0 else len(a & b) / float(u)
    oc_t = set(i for i, s in enumerate(sp) if s['t'] == 'ocean')
    oc_g = set(i for i, g in enumerate(guess) if g['oc'])
    v_t = set(i for i, s in enumerate(sp) if s['v'])
    v_g = set(i for i, g in enumerate(guess) if g['v'])
    inter = union = 0
    wrong = []
    for i, s in enumerate(sp):
        bt, bg = collections.Counter(s['b']), collections.Counter(guess[i]['b'])
        for k in set(bt) | set(bg):
            inter += min(bt[k], bg[k])
            union += max(bt[k], bg[k])
        if (i in oc_t) != (i in oc_g) or (i in v_t) != (i in v_g) or sorted(s['b']) != sorted(guess[i]['b']):
            wrong.append(i)
    out = {'oceans': jac(oc_t, oc_g), 'volcanic': jac(v_t, v_g), 'bonuses': 1.0 if union == 0 else inter / float(union), 'wrong': wrong}
    out['total'] = sum(out[k] * w for k, w in MAPQ_WEIGHTS)
    return out


def hex_geometry(m, R):
    """Pixel centre of every space (pointy-top hexes of radius R) plus the drawing's width and height."""
    rows = m['rows']
    maxn = max(rows)
    w = math.sqrt(3) * R
    pos = []
    for s in m['spaces']:
        n = rows[s['y']]
        pos.append(((maxn - n) * w / 2 + s['i'] * w + w / 2, s['y'] * 1.5 * R + R))
    return pos, maxn * w, (len(rows) - 1) * 1.5 * R + 2 * R


# =====================================================================================
#  Game logic
# =====================================================================================
APP_TITLE = 'Terraforming Mars - Quiz'
MIN_ANSWERS = 3          # a category is only asked if at least this many cards fit (in the chosen expansions)
SEED_VERSION = 6
RNG_BITS = 27
TOPICS = [                      # what kinds of questions to ask (any non-empty combination)
    ('c', 'Cards', 'Questions about project cards, corporations and preludes'),
    ('m', 'Milestones & awards', 'Questions like "Milestone used on the Hellas map"'),
    ('g', 'Global events', 'Turmoil global events: only the current event, its name and the party that gets its delegate'),
    ('b', 'Maps', 'Questions like "Map with titanium on an ocean space" (same expansion rules as milestones & awards). Best used in One answer per question mode or hard mode'),
]
TOPIC_KEYS = 'cmgb'
DEFAULT_TOPICS = 'cmgb'
TOPIC_NAMES = dict((k, n) for k, n, _ in TOPICS)


def norm_topics(topics):
    """'gc' -> 'cg' (canonical order); raises ValueError if nothing is selected."""
    out = ''.join(k for k in TOPIC_KEYS if k in (topics or ''))
    if not out:
        raise ValueError('Select at least one question topic.')
    return out


def topics_text(topics):
    names = [TOPIC_NAMES[k].lower() for k in norm_topics(topics)]
    return ' + '.join(names)
# which milestones / awards exist in each expansion setting (see ma_module() above).  Base = the Tharsis / Hellas / Elysium
# sets; Official adds the other four official boards (Utopia Planitia, Vastitas Borealis, Terra Cimmeria, Amazonis Planitia)
# plus the Venus / Colonies / Turmoil ones; the fan-made maps and the random-selection "modular" extras only appear under "Everything".
MA_MODULES = {'base': {'base'}, 'official': {'base', 'officialmaps', 'venus', 'colonies', 'turmoil'}, 'all': None}
PLAY_MODES = [
    ('single', 'One answer per question', 'Name one fitting answer before time runs out'),
    ('list', 'List as many as you can', 'Name as many fitting answers as possible within the time window'),
    ('wordle', 'Terraformle', 'Wordle-style: find the hidden project card from colour-coded clues'),
    ('maps', 'Map quiz', 'Identify a map from a few of its spaces, or rebuild a whole map from memory'),
]
PLAY_KEYS = [m[0] for m in PLAY_MODES]
PLAY_DEFAULT_SECS = {'single': 30, 'list': 60, 'wordle': 8, 'maps': 30}   # for Terraformle the 'seconds' setting means guesses per card
WORDLE_MIN_GUESSES, WORDLE_MAX_GUESSES, WORDLE_MAX_CARDS = 3, 20, 20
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
HARD_SECONDS, HARD_POINTS = 5, 1      # hard mode: every wrong answer (a real item that doesn't fit) costs this much time and this many points

_DB = None
_MA = None
_CATEGORIES = None
_MA_IDS = set()
_MA_POOL_CACHE = {}
_GE = None
_MAPS = None
_MAP_IDS = set()
_MAP_INFO = {}
_MAP_POOL_CACHE = {}
_GE_IDS = set()
_GE_POOL_CACHE = {}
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


def load_ge():
    global _GE
    if _GE is None:
        _GE = json.loads(zlib.decompress(base64.b64decode(''.join(_GE_BLOB.split()))).decode('utf-8'))
    return _GE


def load_maps():
    global _MAPS
    if _MAPS is None:
        _MAPS = json.loads(zlib.decompress(base64.b64decode(''.join(_MAP_BLOB.split()))).decode('utf-8'))
    return _MAPS


def categories():
    global _CATEGORIES
    if _CATEGORIES is None:
        ma = build_ma_categories(TAG_NAMES)
        ge = build_ge_categories(TAG_NAMES)
        mp, info = build_map_categories(TAG_NAMES)
        _MA_IDS.update(c[0] for c in ma)
        _GE_IDS.update(c[0] for c in ge)
        _MAP_IDS.update(c[0] for c in mp)
        _MAP_INFO.update(info)
        _CATEGORIES = build_categories(TAG_NAMES) + ma + ge + mp
    return _CATEGORIES


def is_ma_cat(cat_id):
    categories()
    return cat_id in _MA_IDS


def is_ge_cat(cat_id):
    categories()
    return cat_id in _GE_IDS


def is_map_cat(cat_id):
    categories()
    return cat_id in _MAP_IDS


def cat_topic(cat_id):
    """'c' = card question, 'm' = milestone / award question, 'g' = global event question, 'b' = map (board) question."""
    return 'm' if is_ma_cat(cat_id) else ('g' if is_ge_cat(cat_id) else ('b' if is_map_cat(cat_id) else 'c'))


def has_desc(cat_id):
    return cat_topic(cat_id) != 'c'


def ge_pool_for(mode):
    if mode not in _GE_POOL_CACHE:
        mods = [m[3] for m in MODES if m[0] == mode][0]
        _GE_POOL_CACHE[mode] = [r for r in load_ge() if ge_in_mode(r, mods)]
    return _GE_POOL_CACHE[mode]


def map_pool_for(mode):
    if mode not in _MAP_POOL_CACHE:
        mods = MAP_MODULES[mode]
        _MAP_POOL_CACHE[mode] = [m for m in load_maps() if mods is None or m['module'] in mods]
    return _MAP_POOL_CACHE[mode]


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
    """One-line explanation of a milestone / award / global event (empty for cards)."""
    if is_ma_cat(cat_id):
        for r in load_ma():
            if r['name'] == name:
                return r['desc'].rstrip('.')
    if is_ge_cat(cat_id):
        for r in load_ge():
            if r['name'] == name:
                return '%s: %s' % (r['party'], r['desc'])
    if is_map_cat(cat_id):
        for m in load_maps():
            if m['name'] == name:
                P = map_profile(m)
                return _MAP_INFO[cat_id](P) if cat_id in _MAP_INFO else '%d spaces, %d oceans' % (P['n'], P['oceans'])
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
        pool = {'m': ma_pool_for, 'g': ge_pool_for, 'b': map_pool_for, 'c': pool_for}[cat_topic(cat_id)](mode)
        if cat_id in MODE_AWARE:
            mods = dict((m[0], m[3]) for m in MODES)[mode]
            _ANSWER_CACHE[key] = sorted((c['name'] for c in pool if pred(c, mods)), key=str.lower)
        else:
            _ANSWER_CACHE[key] = sorted((c['name'] for c in pool if pred(c)), key=str.lower)
    return _ANSWER_CACHE[key]


def available_categories(mode, topics=DEFAULT_TOPICS):
    out = []
    topics = norm_topics(topics)
    for c in categories():
        if cat_topic(c[0]) not in topics:
            continue
        n = len(answers_for(mode, c[0]))
        if (1 <= n < len(map_pool_for(mode))) if cat_topic(c[0]) == 'b' else n >= MIN_ANSWERS:   # a map question needs a real choice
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


def make_questions(mode, count, rng_seed, topics=DEFAULT_TOPICS):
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


def encode_seed(mode, count, seconds, rng_seed, play='single', topics=DEFAULT_TOPICS, hard=False, tiles=0):
    """For the map quiz the 4-bit topics field holds `tiles` instead: 1..14 = identify a map from that many spaces, 15 = rebuild a map."""
    payload = SEED_VERSION
    payload = (payload << 2) | PLAY_KEYS.index(play)
    payload = (payload << 2) | MODE_KEYS.index(mode)
    payload = (payload << 4) | (tiles if play == 'maps' else sum(1 << TOPIC_KEYS.index(k) for k in norm_topics(topics)))
    payload = (payload << 7) | (count - 1)
    payload = (payload << 8) | seconds
    payload = (payload << 1) | (1 if hard and play in ('single', 'list') else 0)
    payload = (payload << RNG_BITS) | (rng_seed & ((1 << RNG_BITS) - 1))
    n = (payload << 5) | _checksum(payload)
    chars = []
    for _ in range(12):
        chars.append(_ALPHABET[n & 31])
        n >>= 5
    s = ''.join(reversed(chars))
    return 'TMQ-%s-%s-%s' % (s[0:4], s[4:8], s[8:12])


def decode_seed(text):
    """Returns (expansion_mode, count, seconds, rng_seed, play_mode, topics, hard, tiles) or raises ValueError.
    tiles is 0 except for the map quiz (1..14 = identify from that many spaces, 15 = rebuild a map)."""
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
    hard = bool(payload & 1)
    payload >>= 1
    seconds = payload & 255
    payload >>= 8
    count = (payload & 127) + 1
    payload >>= 7
    ti = payload & 15
    payload >>= 4
    mi = payload & 3
    payload >>= 2
    pi = payload & 3
    payload >>= 2
    if payload != SEED_VERSION:
        raise ValueError('This seed was made by a different version of the quiz.')
    if mi >= len(MODE_KEYS) or ti == 0 or pi >= len(PLAY_KEYS):
        raise ValueError('Seed contains invalid settings.')
    if PLAY_KEYS[pi] == 'maps':
        if hard or (ti == MAPQ_RECREATE and (count != 1 or seconds != 0)) or (ti != MAPQ_RECREATE and (seconds < MIN_SECONDS or count > MAX_QUESTIONS)):
            raise ValueError('Seed contains invalid settings.')
        return MODE_KEYS[mi], count, seconds, rng_seed, 'maps', DEFAULT_TOPICS, False, ti
    if PLAY_KEYS[pi] == 'wordle':
        if hard:
            raise ValueError('Seed contains invalid settings.')
        if not (WORDLE_MIN_GUESSES <= seconds <= WORDLE_MAX_GUESSES) or count > WORDLE_MAX_CARDS:
            raise ValueError('Seed contains invalid settings.')
    elif seconds < MIN_SECONDS or count > MAX_QUESTIONS:
        raise ValueError('Seed contains invalid settings.')
    return MODE_KEYS[mi], count, seconds, rng_seed, PLAY_KEYS[pi], ''.join(k for i, k in enumerate(TOPIC_KEYS) if ti >> i & 1), hard, 0


def check_answer(mode, cat_id, guess):
    """Returns ('ok', name) | ('wrong', name) | ('outside', name) | ('unknown', None)."""
    g = norm(guess)
    if not g:
        return ('unknown', None)
    if is_ma_cat(cat_id):
        return _check_ma(mode, cat_id, g)
    if is_ge_cat(cat_id):
        return _check_ge(mode, cat_id, g)
    if is_map_cat(cat_id):
        return _check_map(mode, cat_id, g)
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


def _check_map(mode, cat_id, g):
    for n in answers_for(mode, cat_id):
        if norm(n) == g:
            return ('ok', n)
    fits = [m for m in map_pool_for(mode) if m['name'] in answers_for(mode, cat_id)]
    for m in fits:
        if g in map_aliases(m):
            return ('ok', m['name'])
    for m in map_pool_for(mode):
        if g in map_aliases(m):
            return ('wrong', m['name'])
    for m in load_maps():
        if g in map_aliases(m):
            return ('outside', m['name'])
    return ('unknown', None)


def _check_ge(mode, cat_id, g):
    for n in answers_for(mode, cat_id):
        if norm(n) == g:
            return ('ok', n)
    for r in ge_pool_for(mode):
        if norm(r['name']) == g:
            return ('wrong', r['name'])
    for r in load_ge():
        if norm(r['name']) == g:
            return ('outside', r['name'])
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
#  Terraformle (Wordle-style game mode)
# =====================================================================================
MODULE_NAMES = {'base': 'Base', 'corpera': 'Corporate Era', 'prelude': 'Prelude', 'prelude2': 'Prelude 2', 'venus': 'Venus Next',
                'colonies': 'Colonies', 'turmoil': 'Turmoil', 'promo': 'Promo', 'ares': 'Ares', 'moon': 'The Moon',
                'pathfinders': 'Pathfinders', 'starwars': 'Star Wars', 'underworld': 'Underworld'}
TYPE_NAMES = {'automated': 'Green (automated)', 'active': 'Blue (active)', 'event': 'Red (event)'}
WORDLE_COLUMNS = [('cost', 'Cost'), ('type', 'Card type'), ('module', 'Expansion'), ('tags', 'Tags'), ('vp', 'Victory points'),
                  ('q', 'Requirements'), ('i', 'Immediate effects'), ('o', 'Actions & effects')]


def wordle_pool(mode):
    """Project cards that can be the hidden card (and that can be guessed) in the chosen expansions."""
    key = ('wordle', mode)
    if key not in _POOL_CACHE:
        _POOL_CACHE[key] = sorted((c for c in pool_for(mode) if c['kind'] == 'project'), key=lambda c: c['name'].lower())
    return _POOL_CACHE[key]


def wordle_answers(mode, count, rng_seed):
    """The hidden cards of a Terraformle game (distinct, chosen deterministically from the seed)."""
    pool = wordle_pool(mode)
    rng = RNG(rng_seed)
    left = list(range(len(pool)))
    return [pool[left.pop(rng.below(len(left)))]['name'] for _ in range(count)]


def wordle_find(mode, text):
    """-> ('ok', card) | ('outside', name) | ('unknown', None)"""
    g = norm(text)
    if not g:
        return ('unknown', None)
    for c in wordle_pool(mode):
        if norm(c['name']) == g:
            return ('ok', c)
    for c in load_db():
        if c['kind'] == 'project' and norm(c['name']) == g:
            return ('outside', c['name'])
    return ('unknown', None)


def wordle_suggest(mode, text, limit=8):
    g = norm(text)
    if not g:
        return []
    pool = wordle_pool(mode)
    starts = [c['name'] for c in pool if norm(c['name']).startswith(g)]
    inside = [c['name'] for c in pool if g in norm(c['name']) and not norm(c['name']).startswith(g)]
    return (starts + inside)[:limit]


def _digit_states(ans, guess):
    """Wordle colouring of the digits of two numbers (right-aligned by place value)."""
    a, g = str(ans), str(guess)
    n = max(len(a), len(g))
    a, g = a.rjust(n), g.rjust(n)
    res = ['x'] * n
    left = {}
    for i in range(n):
        if g[i] == a[i] and g[i] != ' ':
            res[i] = 'g'
        elif a[i] != ' ':
            left[a[i]] = left.get(a[i], 0) + 1
    for i in range(n):
        if res[i] != 'g' and g[i] != ' ' and left.get(g[i], 0) > 0:
            res[i] = 'y'
            left[g[i]] -= 1
    return [(g[i], res[i]) for i in range(n) if g[i] != ' ']


def _arrow(ans, guess):
    if isinstance(ans, int) and isinstance(guess, int) and ans != guess:
        return '▲' if ans > guess else '▼'
    return ''


def match_tokens(ans_tokens, guess_tokens):
    """Wordle-style comparison of two token lists.  Returns [(token, state, hint)] for the guess tokens, or
    [(None, state, '')] when the guess has none.  Pass 1: identical token = green.  Pass 2: same thing with another amount
    = yellow (with an arrow telling where the answer's amount is).  Pass 3: same kind of thing, different item = yellow."""
    if not guess_tokens:
        return [(None, 'g' if not ans_tokens else 'x', '')]
    used = [False] * len(ans_tokens)
    out = [None] * len(guess_tokens)
    for gi, g in enumerate(guess_tokens):
        for ai, a in enumerate(ans_tokens):
            if not used[ai] and a == g:
                used[ai] = True
                out[gi] = (g, 'g', '')
                break
    for gi, g in enumerate(guess_tokens):
        if out[gi] is None:
            for ai, a in enumerate(ans_tokens):
                if not used[ai] and a[0] == g[0] and a[1] == g[1]:
                    used[ai] = True
                    out[gi] = (g, 'y', _arrow(a[2], g[2]))
                    break
    for gi, g in enumerate(guess_tokens):
        if out[gi] is None:
            for ai, a in enumerate(ans_tokens):
                if not used[ai] and a[0] == g[0] and a[1] != 'vp' and g[1] != 'vp':
                    used[ai] = True
                    out[gi] = (g, 'y', '')
                    break
        if out[gi] is None:
            out[gi] = (g, 'x', '')
    return out


def compare_guess(ans, guess):
    """Compare a guessed project card with the hidden one.  Every column holds colour states: g (green, matches),
    y (yellow, partly), x (grey, no match)."""
    res = {'win': ans['name'] == guess['name']}
    res['cost'] = {'items': [(d, s) for d, s in _digit_states(ans['cost'], guess['cost'])], 'hint': _arrow(ans['cost'], guess['cost'])}
    res['type'] = {'text': TYPE_NAMES[guess['type']], 'state': 'g' if guess['type'] == ans['type'] else 'x'}
    res['module'] = {'text': MODULE_NAMES.get(guess['module'], guess['module']), 'state': 'g' if guess['module'] == ans['module'] else 'x'}
    left = list(ans['tags'])
    items = []
    for t in guess['tags']:
        if t in left:
            left.remove(t)
            items.append((t, 'g'))
        else:
            items.append((t, 'x'))
    res['tags'] = {'items': items, 'hint': _arrow(len(ans['tags']), len(guess['tags'])), 'empty': 'g' if not ans['tags'] else 'x'}
    for k in ('v', 'q', 'i', 'o'):
        res[{'v': 'vp'}.get(k, k)] = {'items': match_tokens(ans['tf'][k], guess['tf'][k])}
    return res


def _signed(a):
    return ('%+d' % a) if isinstance(a, int) else ('+X' if a == 'X' else '')


def _plain(a):
    return str(a) if a not in ('', None) else ''


def token_text(tok):
    """Short human readable text for one feature token (the same function exists in the web version)."""
    cat, key, amt = tok
    pre = ''
    if cat[:1] in ('A', 'E', 'H') and cat != 'v':
        pre = {'A': 'Action: ', 'E': 'Effect: ', 'H': ''}[cat[0]]
        if cat == 'A' and key == 'action':
            return 'Action'
        if cat == 'E' and key == 'effect':
            return 'Effect'
        if cat == 'H':
            return 'holds %ss' % key
        if cat == 'Ew':
            return pre + 'when ' + key
        cat = cat[1:]
    a = _plain(amt)
    if cat == 'p':
        t = '%s %s prod' % (_signed(amt), key)
    elif cat == 's':
        t = '%s %s' % (_signed(amt), key)
    elif cat == 'x':
        if key.startswith('prod '):
            t = '-%s any %s prod' % (a, key[5:])
        else:
            verb, res = key.split(' ', 1)
            t = '%s %s %s' % (verb, a, res)
    elif cat == 'd':
        t = 'draw %s card%s' % (a, '' if amt == 1 else 's')
    elif cat == 'r':
        t = '%s TR' % _signed(amt)
    elif cat == 'g':
        t = '%s %s' % (key, _signed(amt))
    elif cat == 'l':
        t = ('%s× ' % a if isinstance(amt, int) and amt > 1 else '') + (key if key.endswith('tile') else key + ' tile')
    elif cat == 'a':
        res, tgt = key.rsplit(' ', 1)
        t = '%s %s → %s' % (_signed(amt), res, 'this card' if tgt == 'self' else 'any card')
    elif cat == 'n':
        t = 'spend %s %s' % (a, key)
    elif cat in ('u', 'c', 't', 'm'):
        t = key + (' %s' % _signed(amt) if cat == 'm' or (cat == 'u' and key == 'corruption') else (' ×%s' % a if isinstance(amt, int) and amt > 1 else ''))
    elif cat == 'v':
        if key == 'vp':
            t = '%s VP' % a
        elif key == 'special':
            t = 'special VP'
        elif key.startswith('per '):
            t = '1 VP / %s%s' % ('%s ' % a if isinstance(amt, int) and amt > 1 else '', key[4:])
        elif key == 'discount':
            t = 'discount %s' % a if a else 'discount'
        else:
            t = '%s +%s' % (key, a)
    elif cat == 'q':
        if key.endswith(' max'):
            t = '%s ≤ %s' % (key[:-4], a)
        elif a == '':
            t = key
        else:
            t = '%s ≥ %s' % (key, a)
    else:
        t = key
    return pre + t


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
            style.configure('TCheckbutton', background=PANEL, foreground=FG, font=(self.fnt, 11),
                            indicatorbackground='#2a3240', indicatorforeground='#2a3240')
            style.map('TCheckbutton', background=[('active', PANEL)], foreground=[('disabled', '#566074'), ('active', FG)],
                      indicatorbackground=[('selected', ACCENT), ('!selected', '#2a3240')],
                      indicatorforeground=[('selected', '#ffffff'), ('!selected', '#2a3240')])
            style.configure('TButton', font=(self.fnt, 11), padding=8)
            style.configure('Accent.TButton', font=(self.fnt, 12, 'bold'), padding=10, background=ACCENT, foreground='#ffffff')
            style.map('Accent.TButton', background=[('active', '#f08350'), ('disabled', '#555')])
            style.configure('TSpinbox', padding=4)
            style.configure('Timer.Horizontal.TProgressbar', troughcolor=PANEL, background=ACCENT, thickness=10)
            self.container = ttk.Frame(self)
            self.container.pack(fill='both', expand=True)
            self.settings = {'mode': 'official', 'count': 10, 'seconds': 30, 'play': 'single', 'topics': DEFAULT_TOPICS, 'hard': False, 'tiles': 5}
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
            ttk.Label(f, style='Muted.TLabel', wraplength=780, justify='left', text='Name the cards, milestones, awards, global events and maps that fit each category before the clock runs out - or crack the hidden card in Terraformle.').pack(anchor='w', pady=(0, 14))

            panel = ttk.Frame(f, style='Panel.TFrame')
            panel.pack(fill='x')
            inner = ttk.Frame(panel, style='Panel.TFrame')
            inner.pack(fill='x', padx=22, pady=16)

            self.v_count = tk.StringVar(value=str(self.settings['count']))
            self.v_secs = tk.StringVar(value=str(self.settings['seconds']))
            self.v_mode = tk.StringVar(value=self.settings['mode'])
            self.v_play = tk.StringVar(value=self.settings['play'])
            self.v_topics = dict((k, tk.BooleanVar(value=k in self.settings['topics'])) for k in TOPIC_KEYS)
            self.v_hard = tk.BooleanVar(value=bool(self.settings.get('hard')))
            self.v_mqtype = tk.StringVar(value='recreate' if self.settings.get('tiles') == MAPQ_RECREATE else 'identify')
            self.v_tiles = tk.StringVar(value=str(self.settings.get('tiles') if 0 < (self.settings.get('tiles') or 0) < MAPQ_RECREATE else 5))
            self.v_seed = tk.StringVar(value='')

            ttk.Label(inner, style='Panel.TLabel', text='Game mode').pack(anchor='w', pady=(0, 2))
            for key, name, detail in PLAY_MODES:
                r = ttk.Frame(inner, style='Panel.TFrame')
                r.pack(fill='x', anchor='w')
                ttk.Radiobutton(r, text=name, value=key, variable=self.v_play, command=self.on_play_change).pack(side='left')
                ttk.Label(r, style='PanelMuted.TLabel', text='  ' + detail).pack(side='left')

            self.mq_frame = ttk.Frame(inner, style='Panel.TFrame')
            mqr = ttk.Frame(self.mq_frame, style='Panel.TFrame')
            mqr.pack(fill='x', anchor='w')
            ttk.Radiobutton(mqr, text='Identify the map', value='identify', variable=self.v_mqtype, command=self.on_mq_change).pack(side='left')
            ttk.Label(mqr, style='PanelMuted.TLabel', text='  name the map (one guess)    ').pack(side='left')
            ttk.Radiobutton(mqr, text='Rebuild the map', value='recreate', variable=self.v_mqtype, command=self.on_mq_change).pack(side='left')
            ttk.Label(mqr, style='PanelMuted.TLabel', text='  recreate oceans, volcanoes and bonuses (one map)').pack(side='left')
            mqt = ttk.Frame(self.mq_frame, style='Panel.TFrame')
            mqt.pack(fill='x', pady=(4, 0))
            self.lbl_tiles = ttk.Label(mqt, style='Panel.TLabel', text='Spaces shown per map', width=24)
            self.lbl_tiles.pack(side='left')
            self.sp_tiles = ttk.Spinbox(mqt, from_=1, to=MAPQ_MAX_TILES, width=6, textvariable=self.v_tiles)
            self.sp_tiles.pack(side='left')

            row = ttk.Frame(inner, style='Panel.TFrame')
            row.pack(fill='x', pady=(12, 4))
            self.row_count = row
            self.lbl_count = ttk.Label(row, style='Panel.TLabel', text='Number of questions', width=24)
            self.lbl_count.pack(side='left')
            self.sp_count = ttk.Spinbox(row, from_=1, to=MAX_QUESTIONS, width=6, textvariable=self.v_count)
            self.sp_count.pack(side='left')
            row = ttk.Frame(inner, style='Panel.TFrame')
            row.pack(fill='x', pady=4)
            self.lbl_secs = ttk.Label(row, style='Panel.TLabel', text='Seconds per question', width=24)
            self.lbl_secs.pack(side='left')
            self.sp_secs = ttk.Spinbox(row, from_=MIN_SECONDS, to=MAX_SECONDS, width=6, textvariable=self.v_secs)
            self.sp_secs.pack(side='left')

            hrow = ttk.Frame(inner, style='Panel.TFrame')
            hrow.pack(fill='x', pady=(10, 0))
            self.cb_hard = ttk.Checkbutton(hrow, text='Hard mode', variable=self.v_hard)
            self.cb_hard.pack(side='left')
            ttk.Label(hrow, style='PanelMuted.TLabel', text='  One answer mode: a single guess. List mode: each wrong answer costs %d s and %d point. Unknown names are free' % (HARD_SECONDS, HARD_POINTS)).pack(side='left')

            ttk.Label(inner, style='Panel.TLabel', text='Question topics').pack(anchor='w', pady=(12, 2))
            r = ttk.Frame(inner, style='Panel.TFrame')
            r.pack(fill='x', anchor='w')
            self.topic_cbs = []
            for key, name, detail in TOPICS:
                cb = ttk.Checkbutton(r, text=name, variable=self.v_topics[key], command=self.update_info)
                cb.pack(side='left', padx=(0, 18))
                self.topic_cbs.append(cb)
            ttk.Label(inner, style='PanelMuted.TLabel', text='Note: Maps is best used in One answer per question mode or hard mode (only a few maps fit each question).').pack(anchor='w', pady=(2, 0))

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
            if self.winfo_width() > 1000:
                self.geometry('860x850')
            self.prev_play = self.v_play.get()
            self.apply_play_ui()
            self.update_info()

        def on_play_change(self):
            # switch the seconds box to a sensible default for the chosen game mode (only if the user hasn't customised it)
            cur, new, old = self.v_secs.get().strip(), self.v_play.get(), self.prev_play
            if cur == str(PLAY_DEFAULT_SECS[old]):
                self.v_secs.set(str(PLAY_DEFAULT_SECS[new]))
            if new == 'wordle' and self.v_count.get().strip() == '10':
                self.v_count.set('3')
            elif old == 'wordle' and self.v_count.get().strip() == '3':
                self.v_count.set('10')
            self.prev_play = new
            self.apply_play_ui()
            self.update_info()

        def on_mq_change(self):
            self.apply_play_ui()
            self.update_info()

        def apply_play_ui(self):
            play = self.v_play.get()
            wordle, maps = play == 'wordle', play == 'maps'
            rebuild = maps and self.v_mqtype.get() == 'recreate'
            if maps:
                self.mq_frame.pack(fill='x', pady=(8, 0), before=self.row_count)
            else:
                self.mq_frame.pack_forget()
            self.lbl_count.config(text='Number of cards' if wordle else ('Number of rounds' if maps else 'Number of questions'))
            self.lbl_secs.config(text='Guesses per card' if wordle else ('Seconds per round' if maps else 'Seconds per question'))
            self.sp_count.config(to=WORDLE_MAX_CARDS if wordle else MAX_QUESTIONS)
            self.sp_secs.config(from_=WORDLE_MIN_GUESSES if wordle else MIN_SECONDS, to=WORDLE_MAX_GUESSES if wordle else MAX_SECONDS)
            self.sp_count.state(['disabled'] if rebuild else ['!disabled'])
            self.sp_secs.state(['disabled'] if rebuild else ['!disabled'])
            self.sp_tiles.state(['disabled'] if rebuild else ['!disabled'])
            for cb in self.topic_cbs + [self.cb_hard]:
                cb.state(['disabled'] if (wordle or maps) else ['!disabled'])

        def update_info(self):
            mode = self.v_mode.get()
            if self.v_play.get() == 'wordle':
                self.lbl_info.config(text='%d project cards can be the hidden card with this selection (topics do not apply to Terraformle).' % len(wordle_pool(mode)))
                return
            if self.v_play.get() == 'maps':
                self.lbl_info.config(text='%d maps can appear with this selection (the official Amazonis Planitia board is left out for now).' % len(mapq_pool(mode)))
                return
            topics = self.topics_value()
            n = len(available_categories(mode, topics)) if topics else 0
            if not topics:
                self.lbl_info.config(text='Select at least one question topic.')
            elif n == 0:
                self.lbl_info.config(text='No question categories exist for this selection (global events need the official expansions).')
            else:
                self.lbl_info.config(text='%d question categories are available with this selection.' % n)

        def topics_value(self):
            return ''.join(k for k in TOPIC_KEYS if self.v_topics[k].get())

        def read_settings(self):
            if self.v_play.get() == 'maps' and self.v_mqtype.get() == 'recreate':
                return self.v_mode.get(), 1, 0, 'maps', DEFAULT_TOPICS, False, MAPQ_RECREATE
            try:
                count = int(self.v_count.get())
                secs = int(self.v_secs.get())
            except ValueError:
                raise ValueError('Number of questions and seconds must be whole numbers.')
            if self.v_play.get() == 'maps':
                if self.v_mqtype.get() == 'recreate':
                    return self.v_mode.get(), 1, 0, 'maps', DEFAULT_TOPICS, False, MAPQ_RECREATE
                try:
                    tiles = int(self.v_tiles.get())
                except ValueError:
                    raise ValueError('Spaces shown must be a whole number.')
                if not (1 <= tiles <= MAPQ_MAX_TILES):
                    raise ValueError('Spaces shown must be between 1 and %d.' % MAPQ_MAX_TILES)
                if not (1 <= count <= MAX_QUESTIONS):
                    raise ValueError('Number of rounds must be between 1 and %d.' % MAX_QUESTIONS)
                if not (MIN_SECONDS <= secs <= MAX_SECONDS):
                    raise ValueError('Seconds per round must be between %d and %d.' % (MIN_SECONDS, MAX_SECONDS))
                return self.v_mode.get(), count, secs, 'maps', DEFAULT_TOPICS, False, tiles
            if self.v_play.get() == 'wordle':
                if not (1 <= count <= WORDLE_MAX_CARDS):
                    raise ValueError('Number of cards must be between 1 and %d.' % WORDLE_MAX_CARDS)
                if not (WORDLE_MIN_GUESSES <= secs <= WORDLE_MAX_GUESSES):
                    raise ValueError('Guesses per card must be between %d and %d.' % (WORDLE_MIN_GUESSES, WORDLE_MAX_GUESSES))
                return self.v_mode.get(), count, secs, 'wordle', DEFAULT_TOPICS, False, 0
            if not (1 <= count <= MAX_QUESTIONS):
                raise ValueError('Number of questions must be between 1 and %d.' % MAX_QUESTIONS)
            if not (MIN_SECONDS <= secs <= MAX_SECONDS):
                raise ValueError('Seconds per question must be between %d and %d.' % (MIN_SECONDS, MAX_SECONDS))
            if not self.topics_value():
                raise ValueError('Select at least one question topic.')
            return self.v_mode.get(), count, secs, self.v_play.get(), self.topics_value(), bool(self.v_hard.get()), 0

        def load_seed(self):
            try:
                mode, count, secs, _, play, topics, hard, tiles = decode_seed(self.v_seed.get())
            except ValueError as e:
                self.lbl_msg.config(text=str(e), fg=BAD)
                return False
            self.v_mode.set(mode)
            self.v_play.set(play)
            for k in TOPIC_KEYS:
                self.v_topics[k].set(k in topics)
            self.v_hard.set(hard)
            if play == 'maps':
                self.v_mqtype.set('recreate' if tiles == MAPQ_RECREATE else 'identify')
                if tiles != MAPQ_RECREATE:
                    self.v_tiles.set(str(tiles))
            if not (play == 'maps' and tiles == MAPQ_RECREATE):
                self.v_count.set(str(count))
                self.v_secs.set(str(secs))
            self.prev_play = play
            self.apply_play_ui()
            self.update_info()
            if play == 'maps':
                self.lbl_msg.config(text=('Seed loaded: map quiz, rebuild a map, %s.' % dict((m[0], m[1]) for m in MODES)[mode]) if tiles == MAPQ_RECREATE else
                                    'Seed loaded: map quiz, %d round%s, %d spaces shown, %d s each, %s.' % (count, '' if count == 1 else 's', tiles, secs, dict((m[0], m[1]) for m in MODES)[mode]), fg=GOOD)
                return True
            if play == 'wordle':
                self.lbl_msg.config(text='Seed loaded: Terraformle, %d card%s, %d guesses each, %s.' % (count, '' if count == 1 else 's', secs, dict((m[0], m[1]) for m in MODES)[mode]), fg=GOOD)
                return True
            self.lbl_msg.config(text='Seed loaded: %s%s, %d questions, %d s each, %s, %s.' % (
                dict((m[0], m[1]) for m in PLAY_MODES)[play], ' (hard mode)' if hard else '', count, secs, dict((m[0], m[1]) for m in MODES)[mode],
                topics_text(topics)), fg=GOOD)
            return True

        def start(self):
            seed_text = self.v_seed.get().strip()
            try:
                if seed_text:
                    mode, count, secs, rng_seed, play, topics, hard, tiles = decode_seed(seed_text)
                else:
                    mode, count, secs, play, topics, hard, tiles = self.read_settings()
                    rng_seed = _random.SystemRandom().getrandbits(RNG_BITS)
            except ValueError as e:
                self.lbl_msg.config(text=str(e), fg=BAD)
                return
            if play in ('single', 'list') and not available_categories(mode, topics):
                self.lbl_msg.config(text='No question categories exist for that selection (global events need the official expansions).', fg=BAD)
                return
            self.settings = {'mode': mode, 'count': count if tiles != MAPQ_RECREATE else 10, 'seconds': secs if tiles != MAPQ_RECREATE else 30, 'play': play, 'topics': topics, 'hard': hard, 'tiles': tiles}
            self.begin_game(mode, count, secs, rng_seed, play, topics, hard, tiles)

        # ------------------------------------------------------------ quiz screen
        def begin_game(self, mode, count, secs, rng_seed, play='single', topics=DEFAULT_TOPICS, hard=False, tiles=0):
            hard = bool(hard) and play in ('single', 'list')
            self.mode, self.count, self.secs, self.rng_seed, self.play, self.topics, self.hard, self.tiles = mode, count, secs, rng_seed, play, topics, hard, tiles
            self.pen = self.pen_time = 0
            self.seed = encode_seed(mode, count, secs, rng_seed, play, topics, hard, tiles)
            if play == 'wordle':
                self.begin_wordle()
                return
            if play == 'maps':
                if self.winfo_width() > 1000:
                    self.geometry('860x850')
                self.begin_mapq()
                return
            if self.winfo_width() > 1000:
                self.geometry('860x850')
            self.questions = make_questions(mode, count, rng_seed, topics)
            self.results = []
            self.qi = 0
            self.review_t = 0.0
            self.build_quiz()
            self.next_question()

        def total_score(self):
            """Correct answers so far (including the ones named in the question that is still running)."""
            live = len(self.found) if self.state == 'asking' and self.play == 'list' else 0
            return sum(len(r['found']) for r in self.results) + live

        def total_penalty(self):
            """Wrong answers so far that cost points (hard mode)."""
            return sum(r.get('pen', 0) for r in self.results) + (self.pen if self.state == 'asking' else 0)

        def net_score(self):
            return self.total_score() - HARD_POINTS * self.total_penalty()

        def score_text(self):
            if self.hard and self.play == 'list':
                return 'Named: %d   Net: %d' % (self.total_score(), self.net_score())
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
            ttk.Label(f, style='Muted.TLabel', text='%s%s  |  Seed: %s' % (dict((m[0], m[1]) for m in PLAY_MODES)[self.play], ' (hard mode)' if self.hard else '', self.seed)).pack(anchor='w')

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
            self.pen = 0
            self.pen_time = 0
            self.state = 'between'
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
            left = self.secs - self.pen_time - (time.monotonic() - self.t0)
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
                    self.lbl_fb.config(text='✓  %s' % ((name + ' - ' + describe(self.cat_id, name)) if has_desc(self.cat_id) else name), fg=GOOD)
                    self.lbl_score.config(text=self.score_text())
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
                msg = '✗  No %s with that name' % {'m': 'milestone or award', 'g': 'global event', 'b': 'map', 'c': 'card'}[cat_topic(self.cat_id)]
            self.wrong.append(' '.join(guess.split()))
            if self.hard and self.play == 'single' and status in ('wrong', 'outside'):
                self.wrong_msg = msg                      # hard mode, one answer per question: the first real-but-wrong answer ends the question
                self.finish('wrong')
                return
            if self.hard and status in ('wrong', 'outside'):
                self.pen += 1
                self.pen_time += HARD_SECONDS
                msg += '   (-%d s, -%d point)' % (HARD_SECONDS, HARD_POINTS)
                self.lbl_score.config(text=self.score_text())
                if self.secs - self.pen_time - (time.monotonic() - self.t0) <= 0:
                    self.lbl_fb.config(text=msg, fg=BAD)
                    self.finish('timeout')
                    return
            self.lbl_fb.config(text=msg, fg=BAD)
            self.lbl_wrong.config(text='Wrong guesses: ' + ', '.join(self.wrong))
            self.v_guess.set('')
            self.entry.focus_set()

        def skip(self):
            if self.state == 'asking':
                self.finish('done' if self.play == 'list' else 'skip')

        def finish(self, reason, name=None):
            elapsed = min(self.secs, time.monotonic() - self.t0 + self.pen_time)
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
                                 'time': elapsed, 'wrong': list(self.wrong), 'reason': reason, 'examples': examples, 'pen': self.pen})
            self.entry.config(state='disabled')
            self.btn_submit.config(state='disabled')
            self.btn_skip.config(state='disabled')
            self.lbl_score.config(text=self.score_text())
            last = self.qi >= len(self.questions) - 1
            if self.play == 'single' and reason == 'correct':
                extra = (' - ' + describe(self.cat_id, name)) if has_desc(self.cat_id) else ''
                self.lbl_fb.config(text='✓  Correct!  %s%s   (%.1f s%s)' % (name, extra, elapsed, ', -%d point%s for wrong answers' % (self.pen * HARD_POINTS, '' if self.pen * HARD_POINTS == 1 else 's') if self.pen else ''), fg=GOOD)
                self.after(900, self.advance_if_review)
                return
            if self.play == 'single':
                shown = ', '.join(examples[:8]) + (' ...' if len(examples) > 8 else '')
                if has_desc(self.cat_id):
                    shown = '; '.join('%s (%s)' % (x, describe(self.cat_id, x)) for x in examples[:5]) + (' ...' if len(examples) > 5 else '')
                if reason == 'wrong':
                    self.lbl_fb.config(text=self.wrong_msg + '   Hard mode: one guess only.', fg=BAD)
                else:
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

        # ------------------------------------------------------------ Map quiz screens
        def hex_points(self, cx, cy, R):
            return [c for k in range(6) for c in (cx + R * math.sin(math.radians(60 * k)), cy - R * math.cos(math.radians(60 * k)))]

        def draw_hex(self, cv, i, m, pos, R, cell, outline=None, width=1):
            """cell: None (hidden / empty outline) or {'t': space type, 'oc': bool, 'v': bool, 'b': [bonuses]}"""
            tag = 'h%d' % i
            cv.delete(tag)
            cx, cy = pos[i]
            if cell is None:
                fill, line = '#1a212c', outline or '#343d4d'
            else:
                typ = 'ocean' if cell['oc'] else cell['t']
                fill, line = HEX_FILL.get(typ, HEX_FILL['land']), outline or '#0d1015'
            cv.create_polygon(self.hex_points(cx, cy, R * 0.97), fill=fill, outline=line, width=width, tags=(tag, 'hex'))
            if cell is None:
                return
            if cell['v']:
                cv.create_polygon(cx, cy - R * 0.80, cx - R * 0.2, cy - R * 0.47, cx + R * 0.2, cy - R * 0.47, fill='#ff6a3d', outline='#7a1e00', tags=(tag,))
            bs = list(cell['b'])
            if bs:
                r = R * 0.27
                x0 = cx - (len(bs) - 1) * r * 1.05
                for k, b in enumerate(bs):
                    col, lab, fg = BONUS_STYLE.get(b, ('#999999', b[:2].title(), '#000000'))
                    bx = x0 + k * r * 2.1
                    cv.create_oval(bx - r, cy - r + R * 0.12, bx + r, cy + r + R * 0.12, fill=col, outline='#0d1015', tags=(tag,))
                    cv.create_text(bx, cy + R * 0.12, text=lab, fill=fg, font=(self.fnt, max(6, int(R * 0.22)), 'bold'), tags=(tag,))

        def blank_type(self, s):
            """Terrain the player sees before marking anything: the layout (coves, restricted spaces, deflection zones) is given, oceans are not."""
            return 'land' if s['t'] == 'ocean' else s['t']

        def cell_of(self, s):
            return {'t': s['t'], 'oc': s['t'] == 'ocean', 'v': bool(s['v']), 'b': list(s['b'])}

        def draw_map(self, cv, m, R, shown=None, grid=None, marks=None):
            """Draw a whole map: shown = indexes revealed (others blank); grid = the player's cells; marks = {index: outline colour}."""
            pos, w, h = hex_geometry(m, R)
            cv.delete('all')
            for i, s in enumerate(m['spaces']):
                if grid is not None:
                    cell = dict(grid[i], t=self.blank_type(s))
                elif shown is None or i in shown:
                    cell = self.cell_of(s)
                else:
                    cell = None
                self.draw_hex(cv, i, m, pos, R, cell, (marks or {}).get(i), 3 if marks and i in marks else 1)
            return pos

        def mq_new_canvas(self, parent, m, R):
            pos, w, h = hex_geometry(m, R)
            cv = tk.Canvas(parent, width=int(w) + 4, height=int(h) + 4, bg=BG, highlightthickness=0)
            return cv

        def begin_mapq(self):
            self.results = []
            self.qi = 0
            self.review_t = 0.0
            if self.tiles == MAPQ_RECREATE:
                self.rounds = [(mapq_recreate_map(self.mode, self.rng_seed), [])]
                self.build_recreate()
            else:
                self.rounds = mapq_rounds(self.mode, self.count, self.rng_seed, self.tiles)
                self.build_identify()
                self.mq_next()

        def map_named(self, name):
            return [m for m in load_maps() if m['name'] == name][0]

        # ---- identify the map from a few spaces
        def build_identify(self):
            self.clear()
            f = ttk.Frame(self.container)
            f.pack(fill='both', expand=True, padx=34, pady=18)
            top = ttk.Frame(f)
            top.pack(fill='x')
            self.lbl_q = ttk.Label(top, text='', font=(self.fnt, 12, 'bold'))
            self.lbl_q.pack(side='left')
            self.lbl_score = ttk.Label(top, text='', font=(self.fnt, 12, 'bold'))
            self.lbl_score.pack(side='right')
            ttk.Label(f, style='Muted.TLabel', text='Map quiz - identify the map  |  Seed: %s' % self.seed).pack(anchor='w')
            self.lbl_cat = tk.Label(f, text='', bg=BG, fg=FG, font=(self.fnt, 16, 'bold'), anchor='w')
            self.lbl_cat.pack(fill='x', pady=(10, 4))
            self.mq_canvas = tk.Canvas(f, width=520, height=440, bg=BG, highlightthickness=0)
            self.mq_canvas.pack()
            trow = ttk.Frame(f)
            trow.pack(fill='x')
            self.lbl_time = tk.Label(trow, text='', bg=BG, fg=ACCENT, font=(self.fnt, 22, 'bold'), width=5, anchor='w')
            self.lbl_time.pack(side='left')
            self.bar = ttk.Progressbar(trow, style='Timer.Horizontal.TProgressbar', maximum=1000, mode='determinate')
            self.bar.pack(side='left', fill='x', expand=True, padx=(10, 0))
            erow = ttk.Frame(f)
            erow.pack(fill='x', pady=(8, 0))
            self.v_guess = tk.StringVar()
            self.entry = ttk.Entry(erow, textvariable=self.v_guess, font=(self.fnt, 15))
            self.entry.pack(side='left', fill='x', expand=True, ipady=5)
            self.btn_submit = ttk.Button(erow, text='Guess', command=self.mq_submit)
            self.btn_submit.pack(side='left', padx=(8, 0))
            self.btn_skip = ttk.Button(erow, text='Skip', command=self.mq_skip)
            self.btn_skip.pack(side='left', padx=(8, 0))
            self.lbl_fb = tk.Label(f, text='', bg=BG, fg=FG, font=(self.fnt, 13, 'bold'), wraplength=720, justify='left', anchor='w')
            self.lbl_fb.pack(fill='x', pady=(8, 0))
            self.lbl_wrong = tk.Label(f, text='', bg=BG, fg=MUTED, font=(self.fnt, 10), wraplength=720, justify='left', anchor='w')
            self.lbl_wrong.pack(fill='x')
            self.lbl_examples = tk.Label(f, text='', bg=BG, fg=MUTED, font=(self.fnt, 10), wraplength=720, justify='left', anchor='w')
            self.lbl_examples.pack(fill='x')
            self.btn_next = ttk.Button(f, text='Next  ▶', style='Accent.TButton', command=self.mq_advance)
            self.state = 'between'
            self.bind('<Return>', lambda e: self.mq_enter())

        def mq_enter(self):
            if self.state == 'asking':
                self.mq_submit()
            elif self.state == 'review' and time.monotonic() - self.review_t > 0.5:
                self.mq_advance()

        def mq_next(self):
            if self.qi >= len(self.rounds):
                self.show_results()
                return
            name, shown = self.rounds[self.qi]
            self.mq_map, self.mq_shown = self.map_named(name), shown
            self.wrong = []
            self.pen = self.pen_time = 0
            self.lbl_q.config(text='Round %d / %d' % (self.qi + 1, len(self.rounds)))
            self.lbl_score.config(text='Score: %d' % sum(1 for r in self.results if r['found']))
            self.label = 'Which map shows these %d space%s?' % (len(shown), '' if len(shown) == 1 else 's')
            self.lbl_cat.config(text=self.label)
            self.draw_map(self.mq_canvas, self.mq_map, 30, shown=set(shown))
            self.lbl_fb.config(text='', fg=FG)
            self.lbl_wrong.config(text='')
            self.lbl_examples.config(text='')
            self.btn_next.pack_forget()
            self.v_guess.set('')
            self.entry.config(state='normal')
            self.btn_submit.config(state='normal')
            self.btn_skip.config(state='normal')
            self.entry.focus_set()
            self.t0 = time.monotonic()
            self.state = 'asking'
            self.mq_tick()

        def mq_tick(self):
            if self.state != 'asking':
                return
            left = self.secs - (time.monotonic() - self.t0)
            if left <= 0:
                self.lbl_time.config(text='0.0')
                self.bar['value'] = 0
                self.mq_finish('timeout')
                return
            self.lbl_time.config(text='%.1f' % left, fg=BAD if left <= 5 else ACCENT)
            self.bar['value'] = int(1000 * left / self.secs)
            self._after = self.after(50, self.mq_tick)

        def mq_submit(self):
            if self.state != 'asking':
                return
            guess = self.v_guess.get()
            if not norm(guess):
                return
            status, name = mapq_check(self.mode, self.mq_map['name'], self.mq_shown, guess)
            if status in ('ok', 'alt'):
                self.mq_finish('correct', name, alt=(status == 'alt'))
                return
            if status == 'wrong':
                msg = '✗  %s does not look like those spaces' % name
            elif status == 'outside':
                msg = '✗  %s is not part of this quiz (other expansions, or left out for now)' % name
            else:
                msg = '✗  No map with that name'
            self.wrong.append(' '.join(guess.split()))
            if status in ('wrong', 'outside'):          # one guess per round: a real map that is not it ends the round
                self.wrong_msg = msg
                self.mq_finish('wrong')
                return
            self.lbl_fb.config(text=msg, fg=BAD)
            self.lbl_wrong.config(text='Wrong guesses: ' + ', '.join(self.wrong))
            self.v_guess.set('')
            self.entry.focus_set()

        def mq_skip(self):
            if self.state == 'asking':
                self.mq_finish('skip')

        def mq_finish(self, reason, name=None, alt=False):
            elapsed = min(self.secs, time.monotonic() - self.t0)
            self.state = 'review'
            self.review_t = time.monotonic()
            if getattr(self, '_after', None):
                try:
                    self.after_cancel(self._after)
                except Exception:
                    pass
            truth = self.mq_map['name']
            self.results.append({'cat': 'Round %d: %d spaces shown' % (self.qi + 1, len(self.mq_shown)), 'found': [name] if name else [], 'possible': 1, 'time': elapsed,
                                 'wrong': list(self.wrong), 'reason': reason, 'examples': [truth]})
            self.entry.config(state='disabled')
            self.btn_submit.config(state='disabled')
            self.btn_skip.config(state='disabled')
            self.lbl_score.config(text='Score: %d' % sum(1 for r in self.results if r['found']))
            self.draw_map(self.mq_canvas, self.mq_map, 30, marks=dict((i, ACCENT) for i in self.mq_shown))     # reveal the whole map, shown spaces outlined
            if reason == 'correct':
                note = ('   (%s also fits every space shown - the hidden map was %s)' % (name, truth)) if alt else ''
                self.lbl_fb.config(text='✓  Correct!  %s   (%.1f s)%s' % (truth if not alt else name, elapsed, note), fg=GOOD)
            elif reason == 'wrong':
                self.lbl_fb.config(text='%s   One guess only - it was %s.' % (self.wrong_msg, truth), fg=BAD)
            else:
                self.lbl_fb.config(text=("Time's up!" if reason == 'timeout' else 'Skipped.') + '  It was %s.' % truth, fg=WARN)
            others = mapq_alternatives(self.mode, truth, self.mq_shown)
            if others and not alt:
                self.lbl_examples.config(text='Other maps that also match all of the spaces shown: ' + ', '.join(others) + ' (they count as correct too).')
            self.btn_next.config(text='See results' if self.qi >= len(self.rounds) - 1 else 'Next  ▶')
            self.btn_next.pack(anchor='w', pady=(10, 0))
            self.btn_next.focus_set()

        def mq_advance(self):
            if self.state != 'review':
                return
            self.state = 'between'
            self.qi += 1
            self.mq_next()

        # ---- rebuild a whole map
        def build_recreate(self):
            self.clear()
            m = self.map_named(self.rounds[0][0])
            self.mq_map = m
            self.grid = [{'oc': False, 'v': False, 'b': []} for _ in m['spaces']]
            self.mq_R = 30
            self.state = 'asking'
            self.t0 = time.monotonic()
            f = ttk.Frame(self.container)
            f.pack(fill='both', expand=True, padx=28, pady=14)
            top = ttk.Frame(f)
            top.pack(fill='x')
            tk.Label(top, text='Rebuild: %s' % m['name'], bg=BG, fg=FG, font=(self.fnt, 18, 'bold')).pack(side='left')
            self.lbl_time = tk.Label(top, text='0:00', bg=BG, fg=ACCENT, font=(self.fnt, 16, 'bold'))
            self.lbl_time.pack(side='right')
            ttk.Label(f, style='Muted.TLabel', wraplength=800, justify='left',
                      text='Mark the ocean spaces, the volcanic spaces and every placement bonus. Pick a brush, then click a space (right-click removes). Seed: %s' % self.seed).pack(anchor='w')
            body = ttk.Frame(f)
            body.pack(fill='both', expand=True, pady=(6, 0))
            self.mq_body = body
            self.mq_canvas = self.mq_new_canvas(body, m, self.mq_R)
            self.mq_canvas.pack(side='left', anchor='n')
            pal = ttk.Frame(body)
            pal.pack(side='left', fill='y', padx=(14, 0), anchor='n')
            self.v_brush = tk.StringVar(value='ocean_tile')
            brushes = [('ocean_tile', 'Ocean space', HEX_FILL['ocean'], '#ffffff'), ('volcanic', 'Volcanic space', '#ff6a3d', '#2a0a00')]
            brushes += [('b:' + k, MAPQ_BONUS_NAMES[k], BONUS_STYLE[k][0], BONUS_STYLE[k][2]) for k in mapq_bonus_kinds()]
            brushes.append(('clear', 'Clear a space', '#3a4252', '#e8ecf2'))
            for key, name, bg, fg in brushes:
                tk.Radiobutton(pal, text=name, value=key, variable=self.v_brush, indicatoron=0, bg=bg, fg=fg, selectcolor=bg, activebackground=bg, activeforeground=fg,
                               font=(self.fnt, 9, 'bold'), width=20, relief='raised', bd=3, pady=1, command=self.mq_brush_help).pack(pady=1)
            self.lbl_brush = tk.Label(pal, text='', bg=BG, fg=MUTED, font=(self.fnt, 9), wraplength=170, justify='left')
            self.lbl_brush.pack(anchor='w', pady=(6, 0))
            ttk.Button(pal, text='Clear everything', command=self.mq_clear_all).pack(anchor='w', pady=(8, 0))
            self.btn_mq_submit = ttk.Button(pal, text='Submit map', style='Accent.TButton', command=self.mq_submit_map)
            self.btn_mq_submit.pack(anchor='w', pady=(8, 0))
            self.mq_pos = self.draw_map(self.mq_canvas, m, self.mq_R, grid=self.grid)
            self.mq_canvas.bind('<Button-1>', lambda e: self.mq_click(e, 1))
            self.mq_canvas.bind('<Button-3>', lambda e: self.mq_click(e, -1))
            self.mq_canvas.bind('<Button-2>', lambda e: self.mq_click(e, -1))
            self.mq_brush_help()
            self.unbind('<Return>')
            self.mq_clock()

        def mq_brush_help(self):
            b = self.v_brush.get()
            self.lbl_brush.config(text={'ocean_tile': 'Click to mark / unmark an ocean space.', 'volcanic': 'Click to mark / unmark a volcanic space.',
                                        'clear': 'Click to wipe a space (ocean, volcano and bonuses).'}.get(b, 'Click adds one, right-click removes one of this bonus (up to 4 per space).'))

        def mq_clock(self):
            if self.state != 'asking':
                return
            t = int(time.monotonic() - self.t0)
            self.lbl_time.config(text='%d:%02d' % (t // 60, t % 60))
            self._after = self.after(500, self.mq_clock)

        def mq_hit(self, e):
            best, bd = None, (self.mq_R * 0.9) ** 2
            for i, (cx, cy) in enumerate(self.mq_pos):
                d = (cx - e.x) ** 2 + (cy - e.y) ** 2
                if d < bd:
                    best, bd = i, d
            return best

        def mq_click(self, e, sign):
            if self.state != 'asking':
                return
            i = self.mq_hit(e)
            if i is None:
                return
            g, b = self.grid[i], self.v_brush.get()
            if b == 'ocean_tile':
                g['oc'] = (sign > 0)
            elif b == 'volcanic':
                g['v'] = (sign > 0)
            elif b == 'clear':
                if sign > 0:
                    g.update({'oc': False, 'v': False, 'b': []})
            else:
                kind = b[2:]
                if sign > 0 and len(g['b']) < 4:
                    g['b'].append(kind)
                elif sign < 0 and kind in g['b']:
                    g['b'].remove(kind)
            self.draw_hex(self.mq_canvas, i, self.mq_map, self.mq_pos, self.mq_R, dict(g, t=self.blank_type(self.mq_map['spaces'][i])))

        def mq_clear_all(self):
            if self.state != 'asking':
                return
            for g in self.grid:
                g.update({'oc': False, 'v': False, 'b': []})
            self.mq_pos = self.draw_map(self.mq_canvas, self.mq_map, self.mq_R, grid=self.grid)

        def mq_submit_map(self):
            if self.state != 'asking':
                return
            self.state = 'review'
            elapsed = time.monotonic() - self.t0
            m = self.mq_map
            sc = mapq_score(m, self.grid)
            self.mq_result = sc
            self.results.append({'cat': 'Rebuild %s' % m['name'], 'found': [m['name']] if sc['total'] >= 0.5 else [], 'possible': 1, 'time': elapsed, 'wrong': [],
                                 'reason': 'rebuilt', 'examples': [m['name']], 'score': sc['total'], 'parts': dict((k, sc[k]) for k in ('oceans', 'volcanic', 'bonuses')), 'hexes_wrong': len(sc['wrong'])})
            for w in self.mq_body.winfo_children():
                w.destroy()
            R = 21
            pane = ttk.Frame(self.mq_body)
            pane.pack(fill='x', anchor='n')
            marks = dict((i, (GOOD if i not in sc['wrong'] else BAD)) for i in range(len(m['spaces'])))
            for title, kw in (('Your map', {'grid': self.grid, 'marks': marks}), ('Actual map', {})):
                col = ttk.Frame(pane)
                col.pack(side='left', padx=(0, 12), anchor='n')
                tk.Label(col, text=title, bg=BG, fg=FG, font=(self.fnt, 12, 'bold')).pack(anchor='w')
                cv = self.mq_new_canvas(col, m, R)
                cv.pack()
                self.draw_map(cv, m, R, **kw)
            tk.Label(self.mq_body, text='%d%% accurate' % round(100 * sc['total']), bg=BG, fg=ACCENT, font=(self.fnt, 24, 'bold')).pack(anchor='w', pady=(8, 0))
            tk.Label(self.mq_body, bg=BG, fg=MUTED, font=(self.fnt, 11), justify='left', anchor='w', wraplength=800,
                     text='Oceans %d%%   |   Volcanic spaces %d%%   |   Placement bonuses %d%%   |   %d of %d spaces exactly right  (green = right, red = something differs)' % (
                         round(100 * sc['oceans']), round(100 * sc['volcanic']), round(100 * sc['bonuses']), len(m['spaces']) - len(sc['wrong']), len(m['spaces']))).pack(anchor='w')
            ttk.Button(self.mq_body, text='See results', style='Accent.TButton', command=self.show_results).pack(anchor='w', pady=(10, 0))

        # ------------------------------------------------------------ Terraformle screen
        WCOLS = [('name', 'Guess', 150), ('cost', 'Cost', 96), ('type', 'Card type', 122), ('module', 'Expansion', 104), ('tags', 'Tags', 96),
                 ('vp', 'Victory points', 112), ('q', 'Requirements', 150), ('i', 'Immediate effects', 200), ('o', 'Actions & effects', 220)]
        WCOL = {'g': ('#2f7d4b', '#ffffff'), 'y': ('#b08a2e', '#ffffff'), 'x': ('#3a4252', '#c9d0dc')}

        def begin_wordle(self):
            self.answers = wordle_answers(self.mode, self.count, self.rng_seed)
            self.results = []
            self.qi = 0
            self.build_wordle()
            self.next_card()

        def build_wordle(self):
            self.clear()
            self.geometry('1300x900')
            f = ttk.Frame(self.container)
            f.pack(fill='both', expand=True, padx=26, pady=16)
            top = ttk.Frame(f)
            top.pack(fill='x')
            self.lbl_q = ttk.Label(top, text='', font=(self.fnt, 12, 'bold'))
            self.lbl_q.pack(side='left')
            self.lbl_score = ttk.Label(top, text='', font=(self.fnt, 12, 'bold'))
            self.lbl_score.pack(side='right')
            ttk.Label(f, style='Muted.TLabel', text='Terraformle  |  %s  |  Seed: %s' % (dict((m[0], m[1]) for m in MODES)[self.mode], self.seed)).pack(anchor='w')
            lg = tk.Frame(f, bg=BG)
            lg.pack(fill='x', pady=(6, 0))
            for st, txt in (('g', 'matches the hidden card'), ('y', 'close: same kind of thing, other item or amount (▲ hidden value is higher, ▼ lower)'), ('x', 'no match')):
                tk.Label(lg, text='  ', bg=self.WCOL[st][0]).pack(side='left')
                tk.Label(lg, text=' ' + txt + '    ', bg=BG, fg=MUTED, font=(self.fnt, 9)).pack(side='left')
            erow = ttk.Frame(f)
            erow.pack(fill='x', pady=(10, 0))
            self.v_guess = tk.StringVar()
            self.entry = ttk.Entry(erow, textvariable=self.v_guess, font=(self.fnt, 15))
            self.entry.pack(side='left', fill='x', expand=True, ipady=5)
            self.btn_submit = ttk.Button(erow, text='Guess', command=self.submit_wordle)
            self.btn_submit.pack(side='left', padx=(8, 0))
            self.btn_skip = ttk.Button(erow, text='Give up', command=self.giveup_wordle)
            self.btn_skip.pack(side='left', padx=(8, 0))
            self.sug = tk.Listbox(f, height=5, bg=PANEL, fg=FG, selectbackground=ACCENT, selectforeground='#ffffff', relief='flat',
                                  highlightthickness=0, font=(self.fnt, 11), activestyle='none', exportselection=False)
            self.sug_shown = False
            self.v_guess.trace_add('write', lambda *a: self.update_suggestions())
            self.entry.bind('<Down>', self.sug_focus)
            self.sug.bind('<Return>', self.sug_pick)
            self.sug.bind('<Double-Button-1>', self.sug_pick)
            self.sug.bind('<ButtonRelease-1>', self.sug_fill)
            self.sug.bind('<Escape>', lambda e: self.entry.focus_set())
            self.lbl_fb = tk.Label(f, text='', bg=BG, fg=FG, font=(self.fnt, 12, 'bold'), wraplength=1180, justify='left', anchor='w')
            self.lbl_fb.pack(fill='x', pady=(8, 0))
            self.btn_next = ttk.Button(f, text='Next  ▶', style='Accent.TButton', command=self.advance_wordle)
            box = ttk.Frame(f)
            box.pack(side='bottom', fill='both', expand=True, pady=(8, 0))
            self.wbox = box
            self.wcanvas = tk.Canvas(box, bg=BG, highlightthickness=0)
            vs = ttk.Scrollbar(box, orient='vertical', command=self.wcanvas.yview)
            hs = ttk.Scrollbar(box, orient='horizontal', command=self.wcanvas.xview)
            self.wcanvas.configure(yscrollcommand=vs.set, xscrollcommand=hs.set)
            hs.pack(side='bottom', fill='x')
            vs.pack(side='right', fill='y')
            self.wcanvas.pack(side='left', fill='both', expand=True)
            self.wboard = tk.Frame(self.wcanvas, bg=BG)
            self.wcanvas.create_window((0, 0), window=self.wboard, anchor='nw')
            self.wboard.bind('<Configure>', lambda e: self.wcanvas.configure(scrollregion=self.wcanvas.bbox('all')))
            self.wcanvas.bind('<MouseWheel>', lambda e: self.wcanvas.yview_scroll(-1 if e.delta > 0 else 1, 'units'))
            self.state = 'between'
            self.bind('<Return>', lambda e: self.on_enter_wordle())

        def next_card(self):
            if self.qi >= len(self.answers):
                self.show_results()
                return
            name = self.answers[self.qi]
            self.target = [c for c in wordle_pool(self.mode) if c['name'] == name][0]
            self.guesses = []
            self.wnames = []
            self.lbl_q.config(text='Card %d / %d' % (self.qi + 1, len(self.answers)))
            self.lbl_fb.config(text='Type a project card name and press Enter.', fg=MUTED)
            self.btn_next.pack_forget()
            self.v_guess.set('')
            self.entry.config(state='normal')
            self.btn_submit.config(state='normal')
            self.btn_skip.config(state='normal')
            self.t0 = time.monotonic()
            self.state = 'asking'
            self.update_wordle_header()
            self.render_board()
            self.entry.focus_set()

        def update_wordle_header(self):
            left = self.secs - len(self.guesses)
            self.lbl_score.config(text='Guesses left: %d   |   Solved: %d' % (left, sum(1 for r in self.results if r['found'])))

        # --- suggestions
        def update_suggestions(self):
            if self.state != 'asking':
                return
            sugg = wordle_suggest(self.mode, self.v_guess.get())
            exact = len(sugg) == 1 and norm(sugg[0]) == norm(self.v_guess.get())
            if sugg and not exact:
                self.sug.delete(0, 'end')
                for n in sugg:
                    self.sug.insert('end', n)
                self.sug.config(height=min(5, len(sugg)))
                if not self.sug_shown:
                    self.sug.pack(fill='x', pady=(2, 0), after=self.entry.master)
                    self.sug_shown = True
            elif self.sug_shown:
                self.sug.pack_forget()
                self.sug_shown = False

        def sug_focus(self, e=None):
            if self.sug_shown:
                self.sug.focus_set()
                self.sug.selection_clear(0, 'end')
                self.sug.selection_set(0)
                self.sug.activate(0)
            return 'break'

        def sug_fill(self, e=None):
            sel = self.sug.curselection()
            if sel:
                self.v_guess.set(self.sug.get(sel[0]))
                self.entry.focus_set()
                self.entry.icursor('end')

        def sug_pick(self, e=None):
            self.sug_fill()
            self.submit_wordle()
            return 'break'

        def on_enter_wordle(self):
            if self.state == 'asking':
                self.submit_wordle()
            elif self.state == 'review' and time.monotonic() - self.review_t > 0.6:
                self.advance_wordle()

        # --- guessing
        def submit_wordle(self):
            if self.state != 'asking':
                return
            text = self.v_guess.get()
            if not norm(text):
                return
            status, card = wordle_find(self.mode, text)
            if status != 'ok':
                sugg = wordle_suggest(self.mode, text, 1)
                if status == 'outside':
                    self.lbl_fb.config(text='%s is not in the selected expansions.' % card, fg=BAD)
                elif len(sugg) == 1:
                    card = wordle_find(self.mode, sugg[0])[1]
                    status = 'ok'
                else:
                    self.lbl_fb.config(text='No project card with that name - pick one from the list.', fg=BAD)
                    return
            if status != 'ok':
                return
            if card['name'] in self.wnames:
                self.lbl_fb.config(text='You already guessed %s.' % card['name'], fg=WARN)
                return
            self.wnames.append(card['name'])
            self.guesses.append((card, compare_guess(self.target, card)))
            self.v_guess.set('')
            self.render_board()
            self.update_wordle_header()
            if self.guesses[-1][1]['win']:
                self.finish_wordle(True)
            elif len(self.guesses) >= self.secs:
                self.finish_wordle(False)
            else:
                self.lbl_fb.config(text='', fg=FG)
                self.entry.focus_set()

        def giveup_wordle(self):
            if self.state == 'asking':
                self.finish_wordle(False, gave_up=True)

        def finish_wordle(self, won, gave_up=False):
            self.state = 'review'
            self.review_t = time.monotonic()
            if self.sug_shown:
                self.sug.pack_forget()
                self.sug_shown = False
            n = len(self.guesses)
            self.results.append({'cat': 'Card %d' % (self.qi + 1), 'found': [self.target['name']] if won else [], 'possible': 1, 'time': time.monotonic() - self.t0,
                                 'wrong': list(self.wnames), 'reason': 'correct' if won else ('skip' if gave_up else 'fail'), 'examples': [self.target['name']], 'guesses': n})
            self.entry.config(state='disabled')
            self.btn_submit.config(state='disabled')
            self.btn_skip.config(state='disabled')
            if won:
                self.lbl_fb.config(text='✓  %s - found in %d guess%s!' % (self.target['name'], n, '' if n == 1 else 'es'), fg=GOOD)
            else:
                self.lbl_fb.config(text=('Gave up.' if gave_up else 'Out of guesses.') + '  The hidden card was %s.' % self.target['name'], fg=WARN)
                self.render_board(reveal=True)
            self.update_wordle_header()
            last = self.qi >= len(self.answers) - 1
            self.btn_next.config(text='See results' if last else 'Next card  ▶')
            self.btn_next.pack(anchor='w', pady=(8, 0), before=self.wbox)
            self.btn_next.focus_set()

        def advance_wordle(self):
            if self.state != 'review':
                return
            self.state = 'between'
            self.qi += 1
            self.next_card()

        # --- board
        def render_board(self, reveal=False):
            for w in self.wboard.winfo_children():
                w.destroy()
            for ci, (key, title, width) in enumerate(self.WCOLS):
                self.wboard.grid_columnconfigure(ci, minsize=width)
                tk.Label(self.wboard, text=title, bg=BG, fg=MUTED, font=(self.fnt, 9, 'bold')).grid(row=0, column=ci, padx=2, pady=(0, 3), sticky='w')
            rows = []
            if reveal:
                rows.append((self.target, compare_guess(self.target, self.target), True))
            rows += [(c, r, False) for c, r in reversed(self.guesses)]
            for ri, (card, cmp, is_answer) in enumerate(rows, 1):
                self.row_cells(ri, card, cmp, is_answer)
            self.wcanvas.yview_moveto(0)

        def chip(self, parent, text, state, hint='', bold=False):
            bg, fg = self.WCOL[state]
            fr = tk.Frame(parent, bg=bg)
            fr.pack(fill='x', pady=1)
            tk.Label(fr, text=text + ((' ' + hint) if hint else ''), bg=bg, fg=fg, font=(self.fnt, 9, 'bold' if bold else 'normal'),
                     wraplength=180, justify='left', anchor='w', padx=5, pady=2).pack(fill='x')

        def row_cells(self, ri, card, cmp, is_answer):
            def cell(ci):
                fr = tk.Frame(self.wboard, bg=BG, width=self.WCOLS[ci][2] - 6)
                fr.grid(row=ri, column=ci, padx=2, pady=3, sticky='nw')
                return fr
            nm = tk.Label(cell(0), text=('ANSWER: ' if is_answer else '') + card['name'], bg=BG, fg=GOOD if cmp['win'] else FG,
                          font=(self.fnt, 10, 'bold'), wraplength=140, justify='left', anchor='w')
            nm.pack(anchor='w')
            fr = cell(1)
            row = tk.Frame(fr, bg=BG)
            row.pack(anchor='w')
            for d, st in cmp['cost']['items']:
                bg, fg = self.WCOL[st]
                tk.Label(row, text=d, bg=bg, fg=fg, font=(self.fnt, 14, 'bold'), width=2).pack(side='left', padx=1)
            if cmp['cost']['hint']:
                tk.Label(row, text=cmp['cost']['hint'], bg=BG, fg=WARN, font=(self.fnt, 13, 'bold')).pack(side='left', padx=3)
            self.chip(cell(2), cmp['type']['text'], cmp['type']['state'])
            self.chip(cell(3), cmp['module']['text'], cmp['module']['state'])
            fr = cell(4)
            if cmp['tags']['items']:
                for t, st in cmp['tags']['items']:
                    self.chip(fr, t, st)
                if cmp['tags']['hint']:
                    tk.Label(fr, text='%s more tags' % cmp['tags']['hint'] if cmp['tags']['hint'] == '▲' else '%s fewer tags' % cmp['tags']['hint'],
                             bg=BG, fg=WARN, font=(self.fnt, 8)).pack(anchor='w')
            else:
                self.chip(fr, 'no tags', cmp['tags']['empty'])
                if cmp['tags']['hint']:
                    tk.Label(fr, text='▲ has tags', bg=BG, fg=WARN, font=(self.fnt, 8)).pack(anchor='w')
            for ci, key, none_text in ((5, 'vp', 'no VP'), (6, 'q', 'no requirement'), (7, 'i', 'no immediate effect'), (8, 'o', 'no action / effect')):
                fr = cell(ci)
                for tok, st, hint in cmp[key]['items']:
                    self.chip(fr, token_text(tok) if tok else none_text, st, hint)

        # ------------------------------------------------------------ results screen
        def show_results(self):
            self.clear()
            if self.winfo_width() > 1000:
                self.geometry('860x850')
            listing = self.play == 'list'
            wordle = self.play == 'wordle'
            f = ttk.Frame(self.container)
            f.pack(fill='both', expand=True, padx=34, pady=22)
            tk.Label(f, text='Results', bg=BG, fg=FG, font=(self.fnt, 26, 'bold')).pack(anchor='w')
            rebuild = self.play == 'maps' and self.tiles == MAPQ_RECREATE
            if rebuild:
                r0 = self.results[0]
                tk.Label(f, text='%d%% accurate' % round(100 * r0['score']), bg=BG, fg=ACCENT, font=(self.fnt, 20, 'bold')).pack(anchor='w')
                sub = '%s rebuilt in %d:%02d.   Oceans %d%%, volcanic spaces %d%%, placement bonuses %d%%.   %d of %d spaces exactly right.' % (
                    r0['examples'][0], r0['time'] // 60, r0['time'] % 60, round(100 * r0['parts']['oceans']), round(100 * r0['parts']['volcanic']),
                    round(100 * r0['parts']['bonuses']), len(self.mq_map['spaces']) - r0['hexes_wrong'], len(self.mq_map['spaces']))
            elif wordle:
                solved = [r for r in self.results if r['found']]
                tk.Label(f, text='%d / %d cards found' % (len(solved), len(self.results)), bg=BG, fg=ACCENT, font=(self.fnt, 20, 'bold')).pack(anchor='w')
                sub = ('Average: %.1f guesses per solved card.' % (sum(r['guesses'] for r in solved) / float(len(solved)))) if solved else 'No card found this time.'
            elif listing:
                found = sum(len(r['found']) for r in self.results)
                possible = sum(r['possible'] for r in self.results)
                perfect = sum(1 for r in self.results if r['reason'] == 'all')
                tk.Label(f, text='%d named   (%d%% of all possible)' % (found, round(100.0 * found / max(1, possible))), bg=BG, fg=ACCENT, font=(self.fnt, 20, 'bold')).pack(anchor='w')
                sub = '%d of %d categories completed fully.' % (perfect, len(self.results))
            if wordle or rebuild:
                pass
            elif not listing:
                right = sum(1 for r in self.results if r['found'])
                total = len(self.results)
                avg = (sum(r['time'] for r in self.results if r['found']) / right) if right else 0
                tk.Label(f, text='%d / %d correct   (%d%%)' % (right, total, round(100.0 * right / max(1, total))), bg=BG, fg=ACCENT, font=(self.fnt, 20, 'bold')).pack(anchor='w')
                sub = 'Average answer time: %.1f s.' % avg if right else 'No correct answers this time.'
            if self.hard and self.play == 'single':
                nwrong = sum(1 for r in self.results if r['reason'] == 'wrong')
                sub += '  Hard mode (one guess per question): %d wrong first answer%s.' % (nwrong, '' if nwrong == 1 else 's')
            elif self.hard and not wordle:
                pens = sum(r.get('pen', 0) for r in self.results)
                sub += '  Hard mode: %d wrong answer%s cost %d s and %d point%s - net score %d.' % (
                    pens, '' if pens == 1 else 's', pens * HARD_SECONDS, pens * HARD_POINTS, '' if pens * HARD_POINTS == 1 else 's', self.net_score())
            ttk.Label(f, style='Muted.TLabel', wraplength=760, justify='left', text='%s     Seed: %s' % (sub, self.seed)).pack(anchor='w', pady=(0, 10))

            btns = ttk.Frame(f)
            btns.pack(side='bottom', fill='x', pady=(12, 0))
            ttk.Button(btns, text='Play this seed again', command=lambda: self.begin_game(self.mode, self.count, self.secs, self.rng_seed, self.play, self.topics, self.hard, self.tiles)).pack(side='left')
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
                if rebuild:
                    break
                if wordle:
                    txt.insert('end', ('✓ ' if n else '✗ '), 'good' if n else 'bad')
                    txt.insert('end', '%d. %s\n' % (i, r['examples'][0]), 'cat')
                    txt.insert('end', ('     Found in %d guess%s (%.0f s)\n' % (r['guesses'], '' if r['guesses'] == 1 else 'es', r['time'])) if n else
                               '     Not found (%d guess%s)\n' % (r['guesses'], '' if r['guesses'] == 1 else 'es'), 'muted')
                    if r['wrong']:
                        txt.insert('end', '     Guesses: %s\n' % ', '.join(r['wrong']), 'muted')
                    txt.insert('end', '\n')
                    continue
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
                    txt.insert('end', '     Wrong guesses: %s%s\n' % (', '.join(r['wrong']), ('   (%d cost points: -%d)' % (r['pen'], r['pen'] * HARD_POINTS)) if r.get('pen') else ''), 'muted')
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
        print('=== %s: %d cards + %d milestones/awards + %d global events + %d maps, %d categories ===' % (name, len(pool_for(key)), len(ma_pool_for(key)), len(ge_pool_for(key)), len(map_pool_for(key)), len(cats)))
        for cid, grp, label, _ in sorted(cats, key=lambda c: (c[1], c[0])):
            print('  [%-8s] %3d answers  %s' % (grp, len(answers_for(key, cid)), label))


def print_questions(seed):
    mode, count, secs, rng_seed, play, topics, hard, tiles = decode_seed(seed)
    print('Seed %s -> %s, %s mode%s, %s, %d questions, %d s each' % (encode_seed(mode, count, secs, rng_seed, play, topics, hard, tiles), mode, play, ' (hard)' if hard else '', topics, count, secs))
    if play == 'maps':
        if tiles == MAPQ_RECREATE:
            print(' 1. rebuild: %s' % mapq_recreate_map(mode, rng_seed))
        for i, (name, shown) in enumerate(mapq_rounds(mode, count, rng_seed, tiles) if tiles != MAPQ_RECREATE else [], 1):
            print('%2d. %s   (spaces %s; also fits: %s)' % (i, name, shown, ', '.join(mapq_alternatives(mode, name, shown)) or 'nobody else'))
        return
    if play == 'wordle':
        for i, n in enumerate(wordle_answers(mode, count, rng_seed), 1):
            print('%2d. hidden card: %s' % (i, n))
        return
    for i, (cid, label) in enumerate(make_questions(mode, count, rng_seed, topics), 1):
        print('%2d. %s   (%d answers fit)' % (i, label, len(answers_for(mode, cid))))


ALL_TOPIC_COMBOS = [''.join(k for i, k in enumerate(TOPIC_KEYS) if m >> i & 1) for m in range(1, 1 << len(TOPIC_KEYS))]


def selftest():
    assert norm('Nitrogen-Rich  Asteroid') == norm('nitrogen rich asteroid') == 'nitrogenrichasteroid'
    for mode in MODE_KEYS:
        for play in PLAY_KEYS:
            for topics in ALL_TOPIC_COMBOS:
                n, secs = (3, 8) if play == 'wordle' else (17, 45)
                for hard in (False, True):
                    tiles = 6 if play == 'maps' else 0
                    s = encode_seed(mode, n, secs, 123456789 & ((1 << RNG_BITS) - 1), play, topics, hard, tiles)
                    want = (mode, n, secs, 123456789 & ((1 << RNG_BITS) - 1), play, DEFAULT_TOPICS if play == 'maps' else topics, hard and play in ('single', 'list'), tiles)
                    assert decode_seed(s) == want, s
                    assert decode_seed(s.lower().replace('-', ' ')) == want
    s = encode_seed('all', 1, 0, 5, 'maps', DEFAULT_TOPICS, False, MAPQ_RECREATE)
    assert decode_seed(s) == ('all', 1, 0, 5, 'maps', DEFAULT_TOPICS, False, MAPQ_RECREATE)
    for bad in (encode_seed('all', 2, 0, 5, 'maps', DEFAULT_TOPICS, False, MAPQ_RECREATE), encode_seed('all', 3, 2, 5, 'maps', DEFAULT_TOPICS, False, 4)):
        try:
            decode_seed(bad)
            raise AssertionError('bad map seed accepted')
        except ValueError:
            pass
    try:
        decode_seed('TMQ-0000-0000-0001')
        raise AssertionError('bad seed accepted')
    except ValueError:
        pass
    a = make_questions('official', 25, 42)
    assert a == make_questions('official', 25, 42) and len(set(c for c, _ in a)) == 25
    for key in MODE_KEYS:
        for topics in ALL_TOPIC_COMBOS:
            if not available_categories(key, topics):
                continue
            qs = make_questions(key, 30, 7, topics)
            assert all(cat_topic(c) in topics for c, _ in qs)
    assert check_answer('all', 'ge_party_scientists', 'spin off products')[0] == 'ok'
    assert check_answer('official', 'ge_neg', 'Spin-Off Products')[0] == 'wrong'
    assert check_answer('official', 'ge_neg', 'Tired Earth')[0] == 'outside'
    assert check_answer('all', 'ma_map_hellas', 'tactician')[0] == 'ok'
    assert check_answer('all', 'ms_tags', 'spacefarer')[0] == 'ok' and check_answer('all', 'ms_tags', 'Mayor')[0] == 'wrong'
    for key in MODE_KEYS:
        for cid, grp, label, _ in available_categories(key):
            n = len(answers_for(key, cid))
            assert (1 <= n < len(map_pool_for(key))) if cat_topic(cid) == 'b' else n >= MIN_ANSWERS, (key, cid, n)
    # ---- maps, milestones & awards on the official boards, new card categories
    assert [len(map_pool_for(k)) for k in MODE_KEYS] == [3, 7, 12]
    assert check_answer('official', 'map_cost', 'terra cimmeria')[0] == 'ok' and check_answer('all', 'map_cost', 'Terra Cimmeria Fan')[0] == 'wrong'
    assert check_answer('official', 'map_oc_above_8', 'amazonis')[0] == 'ok' and check_answer('base', 'map_oc_above_8', 'Utopia Planitia')[0] == 'outside'
    assert check_answer('all', 'map_oc_titanium_2', 'Hollandia')[0] == 'ok' and check_answer('all', 'map_oc_titanium_2', 'zzz')[0] == 'unknown'
    assert answers_for('all', 'map_no_ma') == ['Hollandia'] and answers_for('official', 'map_noctis') == ['Tharsis']
    assert answers_for('official', 'map_oc_below_0') == ['Elysium'] and 'Tharsis' not in answers_for('all', 'map_multi_5')
    pools = dict((k, set(r['name'] for r in ma_pool_for(k))) for k in MODE_KEYS)
    for board in ('Planetologist', 'Pioneer', 'Lobbyist', 'T. Politician', 'Constructor'):
        assert board in pools['official'] and board not in pools['base'], board
    off = [r for r in ma_pool_for('official') if ma_module(r) == 'officialmaps']
    assert off and all(set(r['boards']) & set(OFFICIAL_NEW_BOARDS) for r in off)
    assert not any(ma_module(r) == 'maps' for r in ma_pool_for('official'))
    assert 'Promo project card' in [c[2] for c in categories() if c[0] == 'promo_project'][0] and answers_for('official', 'promo_project')
    assert all(c['module'] == 'promo' and c['kind'] == 'project' for c in pool_for('official') if c['name'] in answers_for('official', 'promo_project'))
    assert 'Ants' in answers_for('all', 'vp_per2') and 'Decomposers' in answers_for('all', 'vp_per3') and 'Birds' in answers_for('all', 'vp_per1')
    assert 'Rover Construction' in answers_for('all', 'trig_mc') and 'Ironworks' in answers_for('all', 'act_energy')
    assert 'Venus Allies' in answers_for('official', 'exp2') and 'Ants' not in answers_for('all', 'exp2') and answers_for('base', 'exp2') == []
    # ---- map quiz
    for key in MODE_KEYS:
        pool = mapq_pool(key)
        assert all(m['key'] != 'amazonis planitia' for m in pool) and len(pool) == [3, 6, 11][MODE_KEYS.index(key)]
        r = mapq_rounds(key, 12, 31337, 5)
        assert r == mapq_rounds(key, 12, 31337, 5) and all(len(sh) == 5 and sh == sorted(set(sh)) for _, sh in r)
        assert len(set(n for n, _ in r[:len(pool)])) == len(pool)                  # every map once before any repeats
        name, shown = r[0]
        assert mapq_check(key, name, shown, name.upper())[0] == 'ok' and mapq_check(key, name, shown, 'zzzz')[0] == 'unknown'
        assert mapq_check(key, name, shown, 'Amazonis Planitia')[0] == 'outside'
    m = [x for x in load_maps() if x['name'] == 'Hellas'][0]
    perfect = [{'oc': x['t'] == 'ocean', 'v': bool(x['v']), 'b': list(x['b'])} for x in m['spaces']]
    assert abs(mapq_score(m, perfect)['total'] - 1) < 1e-9 and not mapq_score(m, perfect)['wrong']
    blank = [{'oc': False, 'v': False, 'b': []} for _ in m['spaces']]
    sc = mapq_score(m, blank)
    assert sc['oceans'] == 0 and sc['bonuses'] == 0 and sc['volcanic'] == 1 and abs(sc['total'] - 0.15) < 1e-9
    half = [dict(g) for g in perfect]
    for g in half[:5]:
        g['b'] = []
    assert 0.5 < mapq_score(m, half)['total'] < 1
    assert 'Hellas' not in answers_for('all', 'map_vol_any') and 'Tharsis' in answers_for('all', 'map_vol_any')
    # ---- Terraformle
    assert _digit_states(31, 23) == [('2', 'x'), ('3', 'y')] and _digit_states(31, 11) == [('1', 'x'), ('1', 'g')]
    assert _digit_states(31, 31) == [('3', 'g'), ('1', 'g')] and _digit_states(5, 31) == [('3', 'x'), ('1', 'x')]
    assert _digit_states(112, 11) == [('1', 'g'), ('1', 'y')] and _digit_states(21, 12) == [('1', 'y'), ('2', 'y')]
    for key in MODE_KEYS:
        pool = wordle_pool(key)
        assert pool and all(c['kind'] == 'project' and c['tf'] for c in pool)
        a = wordle_answers(key, 20, 99)
        assert a == wordle_answers(key, 20, 99) and len(set(a)) == 20
        card = pool[0]
        assert compare_guess(card, card)['win']
        r = compare_guess(card, card)
        assert all(x[1] == 'g' for k in ('vp', 'q', 'i', 'o') for x in r[k]['items']) and all(x[1] == 'g' for x in r['cost']['items'])
        assert wordle_find(key, card['name'].upper())[0] == 'ok' and wordle_suggest(key, card['name'][:4])
    assert match_tokens([['p', 'steel', 2], ['p', 'heat', 1]], [['p', 'steel', 2], ['p', 'steel', 1], ['s', 'plants', 3]]) == \
        [(['p', 'steel', 2], 'g', ''), (['p', 'steel', 1], 'y', ''), (['s', 'plants', 3], 'x', '')]
    t = match_tokens([['s', 'plants', 4]], [['s', 'steel', 2]]); assert t[0][1] == 'y'
    t = match_tokens([['s', 'steel', 4]], [['s', 'steel', 2]]); assert t == [(['s', 'steel', 2], 'y', '▲')]
    t = match_tokens([['p', 'titanium', 1]], [['p', 'megacredits', 1], ['s', 'steel', 1]]); assert [x[1] for x in t] == ['y', 'x']
    assert match_tokens([], [])[0][1] == 'g' and match_tokens([['d', '', 1]], [])[0][1] == 'x'
    st, nm = check_answer('official', 'corp_big', 'tHaRsIs-republic')
    print('selftest OK  (example check: %s %s)' % (st, nm))


# =====================================================================================
#  Embedded card database (zlib + base64 encoded JSON, generated from the game's source)
# =====================================================================================
_DB_BLOB = """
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
gl+DKqQPOePRVVi52eRQ5xMuOJ39/+D3eT6hE=
"""

#  Embedded global event data (name, party that gets a delegate, expansion, negative?, description)
_GE_BLOB = """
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
Hvz1//AifSCV4=
"""

#  Embedded milestone / award data (name, kind, description, maps, required expansion), from the same source
_MA_BLOB = """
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
"""



_MAP_BLOB = """
eNrtnU1z47gRhv+KS6ekigfxm5zbJpWqPeYwyWVrDrTM2VFFslySPImzlf8e6oMyQDYabwMkJXnmsGtLmgZpAALx9Nvd+O2P2b/q
t9mn2f5btd0td7Ng9lyt6+aNz5c31pun19XhrcdqVzevt5t/72affkuDLMiDIiib//Lm9/RLMNu9VIv68OEfs31jsKqenxqDx+aN
2W5f16vmxeln82+/zz7Ng9nyqfl387j54O34+j+zT0nzbvP7/4JTI5tFXT1DrSRqK+mxlbBtRbmVjlWqWmVHq4i89qLaPnUvmanG
+dE4pow7ZrlqVhzNEvudFier8GgV673U7+qTcdgal6pxAnZOOFetUr1zzFahapXpvWK2ilSrXO+U/kAE1HiEsdrGqWNTqosU27aH
wvP0iY62kbF7O1dMVasY7ddMtUrQfs1VqxTt10K1ysDJFpaqVW7uSeqbGM1V49MwZJTxS/Ni37zYL/fV8/J13RmS6DyR4mM7oXnG
n9rp3ESkGkfGkaGNY9U4Ng4QbZyoxolxnC5/PtlIqjaSGoeNNs5U48w8eqRxrhrn+uhpX0T2/gu1ldMcyNFOuEyA8yxMjo3MbROA
vpN4rjYS2iaCoZFQbSRiHhNsK5HaSmx+XvCtxGorCbNSsq0kaiupbY4YGknVRjL7N51sJFMbyWVT5dJIrjZymm8FOuXj82RNsYXG
cAel2ohwwUnmqrFwwUlC1di64HSMI9U4tc6mjnWsWndWGrt1olrbl5qOdapam5eYjtV5tmWi53ySq1bocz4pVCv0OZ+UqhX6nE/n
qlUme2CkoWpsftx3rCLVinnOc9v29DyDcsu2tmOVqFbm/Sy1S0xT1da8qyVtM9UW3dumuWqVm8emsxG62BeqfSHbjaXn6VRQdIWO
UjZXG0HhKgtVqwyc/1mkWjFU9d5dgannslhtq0WtL4fWTuD7rV6tKoV7f21fu2Mv/AhmuRd97KDYyzfCUTDVCAngHA3bViCWifEe
RRmZbQRkZdIYRWa2J1GCpu+AA2mrMUfQ1icyytC0MYjSdI+BRE0bjwrW7FyDObtthHgmsbhtHbNpIJt0E6CQzT2YYNgmjTnItvcc
R9l2aw6zrf2O0jU1XUCodqNoATajQ8xSs/nSMCUTfcTCsWb8ra4OX0v1hwCRzT5iIRQ7wrBh14TysCMAU4OMArAb+Toiryvrkn8g
x7rmW+UYV7gXvkXypb584/KvG/gayUyGwG7oS4IoCsDmlQnmYKYJEIeN3TcRGDsSsfkPR3n4/B0FsLjZ2hmmDnMXHCmb+drGxPXq
bXdaSc5Q/LfLG8NQsav8a5gFLAJbNVxYAPZiXurKoAxsksdQ2HWjWwHWmoeWBVnGDEVYbtsIi8HmJ+c02jCpZA+vENvpnQNaZrBQ
hFV1+4CS4IW68TU4ViwW44KpTDW+W5A1YLyPXDz/EeVi+FY4DjY38uFEY8PSDqMy6ZmQ6cYfXy+2GnMIbTUenqABxECpmYb+G5SN
aRQdlZ7vTjZ2A2VHNmb/TBCQr6AXOwIxsdlFZWLSFkRgXt22EfHrfvOyrB4Oq9Jyv6zeyfgfpw/+/v7BhZA3X78uF8tq5Roy7aYV
O4rD9XO9/f2teXX+xU0edmPjKwRHGwRsVPjlewuWgLvN0DHNw0dTm62E6i+/WRyZmn1k4En1X517DdsMmKLtfn6pHkyLyvcSe+1A
0ziTf3R9+A6U4QHAeBAgdgPha2jBxoVhGtZlpXyOeeGvpRB+Ay8IdqNfR+zl+m5k/CUvObxizMjrHPXic+MGxWM3/PXRigOxZGwe
F5Z+4XER07CvYszezKiysSMYs4DKEbJ1KwEzMmlsY+Pv1e4wVruHx822rlZqEvE/24/+8v7RYHzsFVLtiMlkau0NwvHtBElPmVDs
Fw5N5QQ75BND9AsvmywN462g0dFsIyAly7Vl7yxkx/RjasUV5x6bIJxDYBxAp8hDdkw8ppwGo+Udq8ZP9ar+vdrXt8q81uexkH09
xeF9vX6pt9X+dVsjJHyMQxs4nRhvBQXkYbRh814ZRmWmiXGDqMVgbAxbF3AxE/rul1tMhQFPoRUjYdOOAnI4uoA8BEszEwHVk1nS
uuGsZPKS42Yjk5dEw7C5+CkhXnsxtaPWbHhs37DcTJI4ytKuCcn7erutHhbL9breqkrz5+P7f31/3w+kHcOxrfw9BUnTV0ZrcfFY
C6ch2x8cNxOfPRRYG+Ks4cJd4oRj842PHJC9WW2e3xCIPu6W02srzD6ZxV7s7MbMV8gh9koaDuTJw+ZLo4hsz0qAgZki9Y8jEPuk
DNPGqEAsTRx204Wp+UhdmYNeRlt2B91wGtBVvgisPDpqArERDtFoaPbWQdJ1RFz20ijcsporSrimThw3xVjfvBj64bZhF5dZOfhl
NF5UXSavidKvSdKdoB4X32kc/+Jdz4Ew3gqHw3all8NiuzUKxmKR2X5pGxZX6+q/m+fljojB/qX9CIvCbtE4nAdhePj/mZKR+tUc
KaeOQcdJH3rh7a9OzLnoq6MDcwE8+sykq1FzKYzZPlmFc/M3xk7Ic4HHiWJlPMKYQObIKRw79qnJJV+eWmQOlTFKHT0bLUiH6shl
4ortOlGjDhKdpW2lH+mY+qKP45FQjRaGIehgnaPJ1S1SRyL3SIvUkTLW9hCzlqUjdVQlqXI6VjMhDxxIo9s/HaTRUH+dmYVBDDo0
C/d3LTvHaKU3Ljk5dtE2Ys09U9r3+hRlas6a8xwppMEVOmFL82aTvmPAsHw3L5o/4WFb7zav20XNis3C4AodtzmZ1KouC3NoW9xO
MF2UL1aduGQXJPO+zyB3GYFE8/GU+mTCQ341Z895TpZuKclz2VzUGdyxWIDO4I7hIC2Dp16l5VsST71KyydF3ynChrsjAd0pVi2A
JvLUEglCo3jqUks+1TxCpT4ZbQtDqk3G81QOxSSe+dSxb3E884pcS7O+TyeS51Kmed/JEzPN0Eie2dZZy02Ufb9OCkvUmcsSm4V9
P04uRfGMWlatZcEyp2U005xAXLireVuepX0vFBxGkWV9L1QEz5Qs7/ugYvlMyYq+Owp+sGdl3w3FR1IEXcRtN1j5vO+LgssS5qFq
zOwTTRePVPvuHpGkQwNQ5JpXCAXEPOm70CT+yDztO9HsZJFnfeeZXeLN877XTBzQnxd955l9fco1T2MJhMjpw1xovsYuLppxrzhP
r1IU8FNEqlXqvusvYrUh1IFTJKpVjvqZ6fEqUrUxxyyOIlMbKWU5hZcxzNVGuo4cc2+0kS2w59PwVStKraHMLTuqnGut5OCYlqFm
VsicAWWkWZcimbiMNeOL71N1eG+rx6ayyDEcTPF1n979fH734uauVqvJq3H6xH+NXl8E3HLg8V7r5WK7eTw8c99/oxrkgr7s3Sc7
eiLwOoLiLs6cgKPQhOlWjpFhT9X+8L07//Ao3Ol1EAVtjEaL6dQtiBpbbL7XloU9dD0CctqSnoMnYE2ZeeUYUMbGsoGhZPeQcUWG
dHHBZOq0PlHdw8u2ebAu9svN8/QnOGpjtljWz4v6vXoQ+ceNGnPmllp1vcMZXQuODBFb5ldtk7zy8PVG1OluKRgDh5iJj2eU3AQX
XSb2bJMxZtTdcI5tMOTsCvU5bZ0pP+8icDr6AvcTTxJ5RsTNhtLoM7ZM5yTpV9Td32Alk9HPgLTlIchLljx8Pc5WU9mShz81n//Z
h7fhaLApkq+mLO4J5DHARU3YjpMVAL2DnCvTWRSToLYp8GvUvKspa3naw8IyQP2mGuEI2l71UVq7xMTfKDozT8bxErPADHS8iCfT
BlrC0692Z+BX0oRzydx5qhY4TtOUM7Gmfo2bviUuVoKcfjUJXN9TkRLs7LSRK3kOVZRETNZDJ22NX49kqBMtrliBZJicrGtUJKGC
0GRE7EbCU1f1HCYBy78eyQB5V4FfkU/uyyKsTqJjs16hxJ+ZP0CJkuBnqRJnbKYB9qNXLPGTp/snitAnlIyL1j4FQL1qmQyD1F7l
QFkcBIHasQYoP+Y3qUlTXocblKIvo0r2LHxiJD9APwueoLcLE/OwhT2nrncyZX2TH7OqyXXKmAwhLf+sZoJHb/woxU38iprcQjGT
YJCiJsH1i5sEAxU50QG7V+hkUF36GmHgULoEzNxtYLajUt306bpa+VO2ozDdDzDvuB5uRaQGQ+thyvaMBvc5epKPhZadREmqDHA4
OFNFHeZucgKPe/KG4TuHMrcg3tsunY9L1z4nbHCjC5+3Qarsox24Qe6ufORptihK4lJ8YeS6oo5adZN2uN8uF/vacHmUtZnLg8hN
rpDhJOHfgMuZBXE8kn604HBrZDYaE86dj4HK2OLDNSxOthHY3Lo+s1Butx5errY/xmAoJ8Y4nORASh6/xodwhIA5/LaDqCzE2w2+
HbGb3G9NcpiGm2RN1tyQHU95lWMp2ZMxbUz9bbM6tKUWDP1VeWsQdXqIUO7AD6SpVGSOmyF05cj5qf66qk8pcpwjAMbnOz+xEi4W
au5AAT7bbCc8t9KTmX2OqxRgsmm2BnKx2tb3HDn3b4M6m8FNsDZk9k6SQ+3I1CxXDq9X93vfVMiUw2rL+LNU3b8DcsxQpDbd/qix
3/IjLXGaA1VsN6QWULRljFl4xh6MLEnbLo9q2Nz3a1wV2yt/2iBqjiple4V5B/Jwb2GAnhSegytAtB87+5xAqZ9ESrQ0qZY9/okc
OLvLDqYM/A6oZPofRWpL5sOIojZWOR5GbWdB+1qJ1JRvwMDWX/4PW8/lVg==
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
