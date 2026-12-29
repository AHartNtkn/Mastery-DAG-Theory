"""Calculates the numbers in PresentTense.md. It follows Machine.lean and Effort.lean, and the skills in Skills.lean.

Effort.lean lists every way of doing a question. That takes too long here, so this goes through the pages that can come up instead."""
import sys
from fractions import Fraction as Q

sys.setrecursionlimit(100000)

# --- The model: a page, marks held in mind, and steps. ---

def name(label): return ('name', label)
def is_name(sign): return isinstance(sign, tuple) and sign[0] == 'name'

class Step:
    """sees: ((dx, dy), mark, name or None); does: ('write', (dx, dy), sign) or ('hold', sign); recalls stay in mind."""
    def __init__(self, label, sees, does, recalls=()):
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

    def charges(self, step, work):
        """The lowest and highest charge of this step from here on: in ways that use it, and in ways that don't."""
        def find():
            if not self.choices(work): return {False: (0, 0)}
            found = {}
            for move in self.choices(work):
                for used, (low, high) in self.charges(step, self.after(work, move[2])).items():
                    now = move[0] is step
                    if now: more = step.parts * self.busy(work, move) + len(step.sees) * (len(step.sees) + 1) // 2
                    else: more = (1 + move[0].parts if move[0] in self.new else 1) if used else 0
                    old = found.get(now or used, (low + more, high + more))
                    found[now or used] = (min(old[0], low + more), max(old[1], high + more))
            return found
        return self.remember(('charges', step, work), find)

    def charge(self, step):
        """None if the step can't come up."""
        found = self.charges(step, self.start).get(True)
        return found and Q(sum(found), 2)

    def later(self, work):
        """Sets of new steps that can still be used from here on, one for each way."""
        return self.remember(('later', work), lambda: frozenset(steps | ({move[0]} & self.new)
            for move in self.choices(work) for steps in self.later(self.after(work, move[2]))) or frozenset([frozenset()]))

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

    def load(self):
        return max((self.busy(work, move) + (len(move[0].sees) if move[0] in self.new else 0) +
            max(len(steps - {move[0]}) for steps in self.later(self.after(work, move[2]))) for work in self.reached() for move in self.choices(work)), default=0)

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
stem = [Step('ends in -er', reads('er') + [((2, 0), None)], ('write', (0, -1), 'regular'))] + \
    [Step('stem before ' + note, [((1, -1), note), ((0, 0), name(0))], ('write', (0, -1), 'stem')) for note in ('regular', 'stem')] + \
    [Step('copy a letter', [((0, -1), 'stem'), ((0, 0), name(0))], ('write', (0, 1), name(0)))]
ENDINGS = {person: [Step(f'{person} -{ENDING[person]} {place}', [((0, -1), 'regular')], ('write', (place, 1), letter), [('subject', person)])
    for place, letter in enumerate(ENDING[person])] for person in PERSONS}
def endings(persons=PERSONS): return [step for person in persons for step in ENDINGS[person]]

def by_heart(verb, persons=PERSONS):
    start = 2 - len(verb)
    return [Step(verb, reads(verb, start) + [((2, 0), None), ((start - 1, 0), None)], ('write', (0, -1), ('known', verb)))] + \
        [Step(f'{person} {form(person, verb)} {place}', [((0, -1), ('known', verb))], ('write', (start + place, 1), letter), [('subject', person)])
         for person in persons for place, letter in enumerate(form(person, verb))]

def learn(known, skill, *questions):
    """Learning cost and load of a skill on these questions, equally weighted. It has to be mastered on them."""
    exercises = [ask(known, skill, *question) for question in questions]
    for question, exercise in zip(questions, exercises): assert exercise.solved(), question
    cost = 0
    for step in skill:
        charges = [charge for exercise in exercises if (charge := exercise.charge(step)) is not None]
        assert charges, step.label
        if step not in known: cost += sum(charges) / len(charges)
    return float(cost), max(exercise.load() for exercise in exercises)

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

    print('Only je, as in Skills.lean:', [learn(*part) for part in (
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
