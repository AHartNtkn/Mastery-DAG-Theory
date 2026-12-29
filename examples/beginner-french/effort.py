"""Calculates the numbers in PresentTense.md. It follows Machine.lean and Effort.lean, and the skills in Skills.lean.

Effort.lean lists every way of doing a question. That takes too long here, so this goes through the pages that can come up instead."""
import random
import sys
from fractions import Fraction as Q

sys.setrecursionlimit(100000)

# --- The model: a page, marks held in mind, and steps. ---

def name(label): return ('name', label)
def is_name(sign): return isinstance(sign, tuple) and sign[0] == 'name'

class Step:
    """sees: ((dx, dy), mark, name or None); does: ('write', (dx, dy), sign) or ('hold', sign); recalls stay in mind.
    A habit treats steps of the same kind alike."""
    def __init__(self, label, sees, does, recalls=(), kind=None):
        self.kind = kind or label
        self.label, self.sees, self.does, self.recalls = label, tuple(sees), does, tuple(recalls)
        self.parts = len(self.sees) + len(self.recalls)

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

def wants(move):
    step, place, act = move
    return ([(act[1], None)] if act[0] == 'write' else []) + [((place[0] + dx, place[1] + dy), sign) for (dx, dy), sign in step.sees]

def fits_wherever(rule, exception):
    ours, theirs = wants(rule), wants(exception)
    def allows(one, other): return other is not None if is_name(one) else one == other
    parts = all(any(at == place for at, _ in theirs) and all(at != place or allows(sign, other) for at, other in theirs) for place, sign in ours)
    names = all(not is_name(one) or one != two or all(a != p or b != q or s == t for a, s in theirs for b, t in theirs)
        for p, one in ours for q, two in ours)
    return parts and names and all(held in exception[0].recalls for held in rule[0].recalls)

def beats(one, other):
    return one[2][0] == other[2][0] == 'write' and one[2][1] == other[2][1] and one[2] != other[2] and \
        fits_wherever(other, one) and not fits_wherever(one, other)

class Exercise:
    """One question, done by a learner who has mastered the known steps while the others are new."""
    def __init__(self, known, skill, page, right):
        self.all = list(dict.fromkeys(list(known) + list(skill)))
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

    def choices(self, work):
        return self.remember(('choices', work), lambda: [move for move in self.moves(work)
            if not any(beats(other, move) for other in self.moves(work))])

    def after(self, work, act):
        return (work[0] | {act[1:]}, work[1]) if act[0] == 'write' else (work[0], work[1] + (act[1],))

    def busy(self, work, move):
        def find():
            still = {other[2] for other in self.moves(self.after(work, move[2]))}
            return 1 + len(work[1]) + sum(act != move[2] and act not in still for act in {other[2] for other in self.moves(work)})
        return self.remember(('busy', work, move[2]), find)

    def follow(self, habit, work=None, seen=None):
        """What comes of working by this habit from here on: for each new step the chance that it is used and its charge times that
        chance, the sets of new steps that can come up, one for each way, and the highest load. The habit gives each kind of step a
        place, lowest first. Moves that it doesn't decide between are equally likely."""
        work, seen = work or self.start, {} if seen is None else seen
        if work in seen: return seen[work]
        now = self.choices(work)
        if not now: return {}, frozenset([frozenset()]), 0
        best = min(habit.get(move[0].kind, len(habit)) for move in now)
        now = [move for move in now if habit.get(move[0].kind, len(habit)) == best]
        charges, sets, load, chance = {}, set(), 0, Q(1, len(now))
        for move in now:
            step, busy = move[0], self.busy(work, move)
            new, looks = step in self.new, len(step.sees)
            later, later_sets, later_load = self.follow(habit, self.after(work, move[2]), seen)
            load = max(load, later_load, busy + (looks if new else 0) + max(len(steps - {step}) for steps in later_sets))
            sets |= {steps | {step} for steps in later_sets} if new else later_sets
            for other in later.keys() | ({step} if new else set()):
                used, charge = later.get(other, (0, 0))
                if other is step: used, charge = 1, charge + step.parts * busy + looks * (looks + 1) // 2
                else: charge += used * (1 + step.parts if new else 1)
                old = charges.get(other, (0, 0))
                charges[other] = (old[0] + chance * used, old[1] + chance * charge)
        seen[work] = charges, frozenset(sets), load
        return seen[work]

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

SUBJECT = {person: Step('subject ' + person, [((0, 0), ('subject', person))], ('hold', ('subject', person)), kind='subject') for person in PERSONS}
def subjects(persons=PERSONS): return [SUBJECT[person] for person in persons]
stem = [Step('ends in -er', reads('er') + [((2, 0), None)], ('write', (0, -1), 'regular'))] + \
    [Step('stem before ' + note, [((1, -1), note), ((0, 0), name(0))], ('write', (0, -1), 'stem'), kind='stem') for note in ('regular', 'stem')] + \
    [Step('copy a letter', [((0, -1), 'stem'), ((0, 0), name(0))], ('write', (0, 1), name(0)))]
ENDINGS = {person: [Step(f'{person} -{ENDING[person]} {place}', [((0, -1), 'regular')], ('write', (place, 1), letter), [('subject', person)], f'ending {place}')
    for place, letter in enumerate(ENDING[person])] for person in PERSONS}
def endings(persons=PERSONS): return [step for person in persons for step in ENDINGS[person]]

def by_heart(verb, persons=PERSONS):
    start = 2 - len(verb)
    return [Step(verb, reads(verb, start) + [((2, 0), None), ((start - 1, 0), None)], ('write', (0, -1), ('known', verb)))] + \
        [Step(f'{person} {form(person, verb)} {place}', [((0, -1), ('known', verb))], ('write', (start + place, 1), letter), [('subject', person)], f'{verb} {place}')
         for person in persons for place, letter in enumerate(form(person, verb))]

def learn(known, skill, *questions, search=True):
    """Learning cost and load of a skill on these questions, equally weighted, by the best habit found, or without a habit. The skill has
    to be mastered on the questions, and the habit has to practise it. The search moves one kind of step at a time, starting from several
    orders. It doesn't always find the best habit."""
    exercises = [ask(known, skill, *question) for question in questions]
    new = exercises[0].new
    for question, exercise in zip(questions, exercises): assert exercise.solved(), question

    def score(order):
        habit = {kind: place for place, kind in enumerate(order)}
        charges, load = {step: [] for step in new}, 0
        for exercise in exercises:
            found, _, most = exercise.follow(habit)
            load = max(load, most)
            for step, (used, charge) in found.items(): charges[step].append(charge / used)
        if not all(charges.values()): return float('inf'), load
        return float(sum(sum(each) / len(each) for each in charges.values())), load

    scores = {}
    def remembered(order):
        if order not in scores: scores[order] = score(order)
        return scores[order]
    best = remembered(())
    if search:
        kinds = sorted({move[0].kind for exercise in exercises for work in exercise.reached() for move in exercise.choices(work)})
        chance = random.Random(0)
        for _ in range(4):
            order = tuple(chance.sample(kinds, len(kinds)))
            while True:
                near = [rest[:place] + (kind,) + rest[place:] for kind in order for rest in [tuple(other for other in order if other != kind)]
                    for place in range(len(order))]
                nearest = min(near, key=remembered)
                if remembered(nearest) >= remembered(order): break
                order = nearest
            best = min(best, remembered(order))
    return best

def all_of(verb, persons=PERSONS): return [(person, verb) for person in persons]

if __name__ == '__main__':
    etre, aller = by_heart('être'), by_heart('aller')
    rule, base = stem + endings(), subjects() + etre

    # The skills of each DAG in an order that respects prerequisites, each with its questions.
    PARTS = {
        'être': (etre, all_of('être')), 'aller': (aller, all_of('aller')), 'regular': (rule, all_of('tuer')),
        **{f'{verb}, {which}': (by_heart(verb, persons), all_of(verb, persons)) for verb in FORMS for which, persons in (('singular', SINGULAR), ('plural', PLURAL))},
        **{f'regular, {which}': (stem + endings(persons), all_of('tuer', persons)) for which, persons in (('singular', SINGULAR), ('plural', PLURAL))}}

    def compare(*names):
        """Whichever skill first needs a subject has the step for it."""
        known, results = [], []
        for part in names:
            steps, questions = PARTS[part]
            steps = subjects([person for person in PERSONS if any(person == asked for asked, _ in questions)]) + steps
            results.append(learn(known, steps, *questions))
            known = list(dict.fromkeys(known + steps))
        assert all(ask(known, [], person, verb).solved() for person in PERSONS for verb in ('être', 'aller', 'tuer', 'parler', 'installer'))
        print(' | '.join(f'{part} {cost:g}' for part, (cost, _) in zip(names, results)), '| total', f'{sum(cost for cost, _ in results):g}', '| load', max(load for _, load in results))

    print('Only je, without a habit and with the best one found:', [learn(*part, search=search) for search in (False, True) for part in (
        (subjects(['je']), stem + endings(['je']), ('je', 'tuer')),
        (subjects(['je']) + stem + endings(['je']), by_heart('aller', ['je']), ('je', 'aller')),
        (subjects(['je']), by_heart('aller', ['je']), ('je', 'aller')),
        (subjects(['je']) + by_heart('aller', ['je']), stem + endings(['je']), ('je', 'tuer')))])
    s, p = ', singular', ', plural'
    compare('être', 'regular', 'aller')
    compare('regular', 'être', 'aller')
    compare('être', 'aller', 'regular')
    compare('être', 'regular' + s, 'regular' + p, 'aller')
    compare('être', 'regular' + p, 'regular' + s, 'aller')
    compare('être' + s, 'regular' + s, 'regular' + p, 'être' + p, 'aller' + s, 'aller' + p)
    compare('être' + s, 'aller' + s, 'regular' + s, 'regular' + p, 'être' + p, 'aller' + p)

    print('\ntuer and parler by heart, after être:', *(learn(base, by_heart(verb), *all_of(verb)) for verb in ('tuer', 'parler')))
    FORMS['manger'] = dict(zip(PERSONS, ['mange', 'manges', 'mange', 'mangeons', 'mangez', 'mangent']))
    geons = [Step(f'-geons {place}', [((0, -1), 'regular'), ((-1, 0), 'g')], ('write', (place, 1), letter), [('subject', 'nous')]) for place, letter in enumerate('eons')]
    print('nous mangeons, after the rule:', learn(base + rule, geons, ('nous', 'manger')), 'all of manger right:', all(ask(base + rule + geons, [], person, 'manger').solved() for person in PERSONS))

    print('\nTwo ways of noticing aller that come too late, with the rule mastered:')
    irregular = ['je', 'tu', 'il', 'ils']
    notice, forms = by_heart('aller')[0], by_heart('aller', irregular)[1:]
    late = [Step('aller, ' + person, notice.sees, notice.does, [('subject', person)]) for person in irregular] + forms
    halves = [Step('al-', [((-4, 0), None), ((-3, 0), 'a'), ((-2, 0), 'l')], ('write', (-3, -1), 'al')),
        Step('al-ler', [((-3, -1), 'al'), ((-1, 0), 'l'), *reads('er'), ((2, 0), None)], ('write', (0, -1), ('known', 'aller')))] + forms
    at_once = [Step('aller, ' + person, (((-5, 0), ('subject', person)), *notice.sees), notice.does) for person in irregular] + forms
    for what, steps in (('subject in mind', late), ('in two halves', halves), ('subject seen at once', at_once)):
        ends = ask(base + rule + steps, [], 'je', 'aller').answers()
        print(' ', what, sorted({''.join(last.get((place, 1), '') for place in range(5)) for last in ends}))
    print('Seen at once, the rule does nous and vous:', learn(base + rule, at_once, *all_of('aller', irregular)), all(ask(base + rule + at_once, [], person, 'aller').solved() for person in PERSONS))
