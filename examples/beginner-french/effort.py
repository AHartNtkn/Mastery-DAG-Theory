"""Calculates the numbers in PresentTense.md. It follows Machine.lean and Effort.lean, and the skills in Skills.lean.

Effort.lean lists every way of doing a question. That takes too long here, so this goes through the pages that can come up instead."""
import sys
from fractions import Fraction as Q

sys.setrecursionlimit(100000)

# --- The model: a page, marks held in mind, and steps. ---

def name(label): return ('name', label)
def is_name(sign): return isinstance(sign, tuple) and sign[0] == 'name'

def side(far): return (far > 0) - (far < 0)

def prefixes(path): return [path[:count] for count in range(len(path) + 1)]

def routes(places):
    """Ways to these squares, as in Looks.lean: each goes from the nearest square that was already looked at, slanting first and then straight."""
    known, found = [((0, 0), ())], []
    for to in places:
        start, path = min(known, key=lambda one: max(abs(to[0] - one[0][0]), abs(to[1] - one[0][1])))
        far = to[0] - start[0], to[1] - start[1]
        while far != (0, 0):
            move = side(far[0]), side(far[1])
            path, far = path + (move,), (far[0] - move[0], far[1] - move[1])
        found.append(path)
        known = [((sum(x for x, _ in part), sum(y for _, y in part)), part) for part in prefixes(path)] + known
    return found

def looked(places):
    """How many squares the learner goes through to get to these."""
    return len({(), *(part for path in routes(places) for part in prefixes(path))})

class Step:
    """sees: ((dx, dy), mark, name or None); does: ('write', (dx, dy), sign) or ('hold', sign); recalls stay in mind."""
    def __init__(self, label, sees, does, recalls=()):
        self.label, self.sees, self.does, self.recalls = label, tuple(sees), does, tuple(recalls)
        self.parts = looked([place for place, _ in self.sees] + ([does[1]] if does[0] == 'write' else [])) + len(self.recalls)
        self.key = self.sees, self.does, self.recalls
        self.hash = hash(self.key)

    # As in Lean, two steps that see and do the same are one step, whatever they are called.
    def __eq__(self, other): return self is other or isinstance(other, Step) and self.key == other.key
    def __hash__(self): return self.hash

    def places(self, page):
        first = next(place for place, sign in self.sees if sign is not None)
        return [(x - first[0], y - first[1]) for x, y in page]

    def act(self, page, mind, place):
        names = {}
        for (dx, dy), sign in self.sees:
            mark = page.get((place[0] + dx, place[1] + dy))
            if sign is None or mark is None:
                if sign is not mark: return None
            elif is_name(sign):
                if names.setdefault(sign, mark) != mark: return None
            elif sign != mark: return None
        if any(mark not in mind for mark in self.recalls): return None
        mark = names.get(self.does[-1], self.does[-1])
        if self.does[0] == 'hold': return None if mark in mind else ('hold', mark)
        site = (place[0] + self.does[1][0], place[1] + self.does[1][1])
        return None if site in page else ('write', site, mark)

class Limit:
    """Don't use this rule where this is seen as well. The places are relative to where the rule is used, and there are no names."""
    def __init__(self, label, rule, sees):
        self.label, self.rule, self.sees, self.parts = label, rule, tuple(sees), looked([place for place, _ in sees])

    def stops(self, page, move):
        return move[0] == self.rule and all(page.get((move[1][0] + dx, move[1][1] + dy)) == mark for (dx, dy), mark in self.sees)

class Exercise:
    """One question, done by a learner who has mastered the known steps while the others are new. A skill has steps and
    limits on steps."""
    def __init__(self, known, skill, page, right):
        everything = dict.fromkeys(list(known) + list(skill))
        self.all = [entry for entry in everything if isinstance(entry, Step)]
        self.limits = [entry for entry in everything if isinstance(entry, Limit)]
        self.new, self.right = {step for step in skill if step not in known}, right
        self.start = (frozenset(page.items()), ())
        self.cache = {}

    def remember(self, key, value):
        if key not in self.cache: self.cache[key] = value()
        return self.cache[key]

    def moves(self, work):
        def find():
            page = dict(work[0])
            return [(step, place, act) for step in self.all for place in step.places(page)
                    if (act := step.act(page, work[1], place))]
        return self.remember(('moves', work), find)

    def stopped(self, work, move): return [limit for limit in self.limits if limit.stops(dict(work[0]), move)]

    def choices(self, work):
        return self.remember(('choices', work), lambda: [move for move in self.moves(work) if not self.stopped(work, move)])

    def after(self, work, act):
        return (work[0] | {act[1:]}, work[1]) if act[0] == 'write' else (work[0], work[1] + (act[1],))

    def busy(self, work, move):
        """What the learner thinks about at a step apart from anything new: the act, the marks held in mind, and the options ruled out."""
        def find():
            still = {other[2] for other in self.choices(self.after(work, move[2]))}
            return 1 + len(work[1]) + len({other[2] for other in self.choices(work)} - {move[2]} - still)
        return self.remember(('busy', work, move[2]), find)

    def follow(self, work=None, seen=frozenset()):
        """What comes of working on from here: for everything new the chance that it comes up and its charge times that chance, the sets of
        new things that can come up, one for each way, and the highest load. All the moves that no limit stops are equally likely."""
        work = work or self.start
        def find():
            stopping = {limit for move in self.moves(work) for limit in self.stopped(work, move)}
            noticed = frozenset(limit for limit in self.limits if limit in self.new and limit in stopping and limit not in seen)
            now = self.choices(work)
            if not now: return {limit: (1, limit.parts) for limit in noticed}, frozenset([noticed]), sum(limit.parts for limit in noticed)
            charges, sets, load = {}, set(), 0
            for move in now:
                later, more, most = self.follow(self.after(work, move[2]), seen | noticed)
                uses = noticed | ({move[0]} & self.new)
                sets |= {entries | uses for entries in more}
                load = max(load, most, self.busy(work, move) + sum(entry.parts for entry in uses) + max(len(entries - uses) for entries in more))
                for entry in uses | set(later):
                    used, charge = later.get(entry, (0, 0))
                    if entry in uses: used, charge = 1, charge + entry.parts
                    else: charge += used
                    old = charges.get(entry, (0, 0))
                    charges[entry] = old[0] + Q(used) / len(now), old[1] + Q(charge) / len(now)
            return charges, frozenset(sets), load
        return self.remember(('follow', work, seen), find)

    def reached(self):
        def find():
            seen, todo = {self.start}, [self.start]
            while todo:
                work = todo.pop()
                for move in self.choices(work):
                    later = self.after(work, move[2])
                    if later not in seen: seen.add(later); todo.append(later)
            return seen
        return self.remember('reached', find)

    def answers(self): return [dict(work[0]) for work in self.reached() if not self.choices(work)]
    def solved(self): return all(map(self.right, self.answers()))

# --- French. ---

PERSONS = ['je', 'tu', 'il', 'nous', 'vous', 'ils']
SINGULAR, PLURAL = PERSONS[:3], PERSONS[3:]
ENDING = dict(zip(PERSONS, ['e', 'es', 'e', 'ons', 'ez', 'ent']))
FORMS = {'être': dict(zip(PERSONS, ['suis', 'es', 'est', 'sommes', 'êtes', 'sont'])),
         'aller': dict(zip(PERSONS, ['vais', 'vas', 'va', 'allons', 'allez', 'vont']))}

def form(person, verb): return FORMS[verb][person] if verb in FORMS else verb[:-2] + ENDING[person]

def ask(known, skill, person, verb):
    answer = form(person, verb)
    page = {(-2, 0): ('subject', person), **{(place, 0): letter for place, letter in enumerate(verb)}}
    return Exercise(known, skill, page, lambda last: (len(answer), 1) not in last and
        all(last.get((place, 1)) == letter for place, letter in enumerate(answer)))

def reads(word, start=0): return [((start + place, 0), letter) for place, letter in enumerate(word)]

SUBJECT = {person: Step('subject ' + person, [((0, 0), ('subject', person))], ('hold', ('subject', person))) for person in PERSONS}
def subjects(persons=PERSONS): return [SUBJECT[person] for person in persons]
notice_er = Step('ends in -er', reads('er') + [((2, 0), None)], ('write', (0, -1), 'regular'))
stem = [notice_er] + \
    [Step('stem before ' + note, [((0, 0), name(0)), ((1, -1), note)], ('write', (0, -1), 'stem')) for note in ('regular', 'stem')] + \
    [Step('copy a letter', [((0, 0), name(0)), ((0, -1), 'stem')], ('write', (0, 1), name(0)))]
ENDINGS = {person: [Step(f'{person} -{ENDING[person]} {place}', [((0, 0), 'regular')], ('write', (place, 2), letter), [('subject', person)])
    for place, letter in enumerate(ENDING[person])] for person in PERSONS}
def endings(persons=PERSONS): return [step for person in persons for step in ENDINGS[person]]

def by_heart(verb, persons=PERSONS):
    start = 2 - len(verb)
    return [Step(verb, reads(verb, start) + [((2, 0), None), ((start - 1, 0), None)], ('write', (0, -1), ('known', verb)))] + \
        [Step(f'{person} {form(person, verb)} {place}', [((0, 0), ('known', verb))], ('write', (start + place, 2), letter), [('subject', person)])
         for person in persons for place, letter in enumerate(form(person, verb))]

def irregular(verb):
    start = 2 - len(verb)
    return [Limit(verb + ' is not regular', notice_er, reads(verb[:-2], start) + [((start - 1, 0), None)])]

def learn(known, skill, *questions):
    """Learning cost and load of a skill on these questions, equally weighted. It has to be mastered on them."""
    exercises = [ask(known, skill, *question) for question in questions]
    charges, load = {entry: [] for entry in exercises[0].new}, 0
    for question, exercise in zip(questions, exercises):
        assert exercise.solved(), question
        found, _, most = exercise.follow()
        load = max(load, most)
        for entry, (used, charge) in found.items(): charges[entry].append(charge / used)
    assert all(charges.values()), [entry.label for entry, each in charges.items() if not each]
    return float(sum(sum(each) / len(each) for each in charges.values())), load

def all_of(verb, persons=PERSONS): return [(person, verb) for person in persons]

if __name__ == '__main__':
    etre, aller = by_heart('être'), by_heart('aller')
    rule, base = stem + endings(), subjects() + etre
    SKILLS = {'être': lambda persons: by_heart('être', persons), 'aller': lambda persons: by_heart('aller', persons),
        'regular': lambda persons: stem + endings(persons)}
    LIMIT = irregular('aller')

    def compare(*names):
        """Whichever skill first needs a subject has the step for it. Whichever of the rule and aller comes second has the limit, and the
        rule then needs questions about aller."""
        known, results, had = [], [], {}
        for part in names:
            verb, _, which = part.partition(', ')
            persons = {'': PERSONS, 'singular': SINGULAR, 'plural': PLURAL}[which]
            skill, questions = subjects(persons) + SKILLS[verb](persons), all_of('tuer' if verb == 'regular' else verb, persons)
            if verb == 'aller' and 'regular' in had: skill += LIMIT
            if verb == 'regular' and 'aller' in had:
                skill += LIMIT
                if not set(LIMIT) <= set(known): questions += all_of('aller', [person for person in persons if person in had['aller']])
            results.append(learn(known, skill, *questions))
            known = list(dict.fromkeys(known + skill))
            had.setdefault(verb, []).extend(persons)
        assert all(ask(known, [], person, verb).solved() for person in PERSONS for verb in ('être', 'aller', 'tuer', 'parler', 'installer'))
        total, load = sum(cost for cost, _ in results), max(load for _, load in results)
        print(' | '.join(f'{part} {cost:g}' for part, (cost, _) in zip(names, results)), '| total', f'{total:g}', '| load', load)

    je = ['je']
    first, regular, going = subjects(je), stem + endings(je), by_heart('aller', je)
    late = [Step('aller, late', going[0].sees, going[0].does, [('subject', 'je')])] + going[1:]
    print('Only je, as in Skills.lean:')
    for name, *part in (('the rule', first, regular, ('je', 'tuer')), ('then aller', first + regular, going + LIMIT, ('je', 'aller')),
            ('aller first', first, going, ('je', 'aller')), ('then the rule', first + going, regular + LIMIT, ('je', 'tuer'), ('je', 'aller')),
            ('aller noticed late, after the rule', first + regular, late + LIMIT, ('je', 'aller'))): print(' ', name, *learn(*part))

    s, p = ', singular', ', plural'
    print()
    for order in (('être', 'regular', 'aller'), ('regular', 'être', 'aller'), ('être', 'aller', 'regular'),
            ('être', 'regular' + s, 'regular' + p, 'aller'), ('être', 'regular' + p, 'regular' + s, 'aller'),
            ('être' + s, 'regular' + s, 'regular' + p, 'être' + p, 'aller' + s, 'aller' + p),
            ('être' + s, 'aller' + s, 'regular' + s, 'regular' + p, 'être' + p, 'aller' + p)):
        compare(*order)

    print('\ntuer and parler by heart, after être:', *(learn(base, by_heart(verb), *all_of(verb)) for verb in ('tuer', 'parler')))
    print('aller after être, without the rule and with it:', learn(base, aller, *all_of('aller')), learn(base + rule, aller + LIMIT, *all_of('aller')))

    persons = ['je', 'tu', 'il', 'ils']
    some = by_heart('aller', persons)
    some = [Step('aller, ' + person, (*some[0].sees, ((-5, 0), ('subject', person))), some[0].does) for person in persons] + some[1:] + \
        [Limit('aller, ' + person, notice_er, [*LIMIT[0].sees, ((-5, 0), ('subject', person))]) for person in persons]
    print('only je, tu, il and ils irregular:', learn(base + rule, some, *all_of('aller', persons)),
        'all of aller right:', all(ask(base + rule + some, [], person, 'aller').solved() for person in PERSONS))

    FORMS['manger'] = dict(zip(PERSONS, ['mange', 'manges', 'mange', 'mangeons', 'mangez', 'mangent']))
    geons = [Step(f'-geons {place}', [((0, 0), 'regular'), ((-1, 1), 'g')], ('write', (place, 2), letter), [('subject', 'nous')]) for place, letter in enumerate('eons')] + \
        [Limit(f'-ons {place} after g', step, [((-1, 1), 'g')]) for place, step in enumerate(ENDINGS['nous'])]
    print('nous mangeons, after the rule:', learn(base + rule, geons, ('nous', 'manger')), 'all of manger right:', all(ask(base + rule + geons, [], person, 'manger').solved() for person in PERSONS))
