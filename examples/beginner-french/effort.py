"""Calculates the effort numbers in PresentTense.md. It follows Machine.lean and Effort.lean, and the skills in Skills.lean."""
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

class Exercise:
    """One question, done by a learner who has mastered the known steps while the others are new."""
    def __init__(self, known, new, page, right):
        self.all, self.new, self.right = list(known) + list(new), set(new), right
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

    def after(self, work, act):
        return (work[0] | {act[1:]}, work[1]) if act[0] == 'write' else (work[0], work[1] + (act[1],))

    def average(self, work, value):
        """Each thing to do is equally likely, and then each step that offers it."""
        groups = {}
        for move in self.moves(work): groups.setdefault(move[2], []).append(move)
        return sum(sum(map(value, group), Q(0)) / len(group) for group in groups.values()) / len(groups) if groups else Q(0)

    def needed(self, work, site):
        """How likely it is that a new step still looks at this place."""
        def looks(step, place): return step in self.new and any((place[0] + dx, place[1] + dy) == site for (dx, dy), _ in step.sees)
        return self.remember(('needed', work, site), lambda: self.average(work, lambda move:
            Q(1) if looks(*move[:2]) else self.needed(self.after(work, move[2]), site)))

    def work(self, now=None):
        now = now or self.start
        options = {move[2] for move in self.moves(now)}
        def value(move):
            later = self.after(now, move[2])
            still = {other[2] for other in self.moves(later)}
            load = 1 + len(now[1]) + sum(act != move[2] and act not in still for act in options) + \
                sum(self.needed(later, site) for site, _ in now[0])
            return (1 + len(move[0].sees) if move[0] in self.new else 1) * load + self.work(later)
        return self.remember(('work', now), lambda: self.average(now, value))

    def times(self, step, now=None):
        now = now or self.start
        return self.remember(('times', step, now), lambda: self.average(now, lambda move:
            (move[0] is step) + self.times(step, self.after(now, move[2]))))

    def ends(self):
        seen, todo, pages = {self.start}, [self.start], []
        while todo:
            work = todo.pop()
            if not self.moves(work): pages.append(dict(work[0]))
            for move in self.moves(work):
                later = self.after(work, move[2])
                if later not in seen: seen.add(later); todo.append(later)
        return pages

    def solved(self): return all(map(self.right, self.ends()))

# --- French. ---

PERSONS = ['je', 'tu', 'il', 'nous', 'vous', 'ils']
SINGULAR, PLURAL = PERSONS[:3], PERSONS[3:]
ENDING = dict(zip(PERSONS, ['e', 'es', 'e', 'ons', 'ez', 'ent']))
FORMS = {'être': dict(zip(PERSONS, ['suis', 'es', 'est', 'sommes', 'êtes', 'sont'])),
         'aller': dict(zip(PERSONS, ['vais', 'vas', 'va', 'allons', 'allez', 'vont']))}
ALPHABET = 'abcdefghijklmnopqrstuvwxyzàâçéèêëîïôû'
VOWELS = 'aeiouyàâéèêëîïôû'

def form(person, verb): return FORMS[verb][person] if verb in FORMS else verb[:-2] + ENDING[person]

def ask(known, new, person, verb):
    answer = form(person, verb)
    page = {(-2, 0): ('subject', person), **{(place, 0): letter for place, letter in enumerate(verb)}}
    return Exercise(known, new, page, lambda last: (len(answer), 1) not in last and
        all(last.get((place, 1)) == letter for place, letter in enumerate(answer)))

def reads(word, start=0): return [((start + place, 0), letter) for place, letter in enumerate(word)]
def ends_in(before): return reads(before + 'er', -len(before)) + [((2, 0), None)]

subjects = [Step('subject ' + person, [((0, 0), ('subject', person))], ('hold', ('subject', person))) for person in PERSONS]
notice_er = Step('ends in -er', ends_in(''), ('hold', 'regular'))
copy_letter = Step('copy a letter', [((0, 0), name(0)), ((1, 0), name(1)), ((2, 0), name(2)), ((0, -1), None)],
    ('write', (0, 1), name(0)), ['regular'])
def endings(persons): return [Step(f'{person} -{ENDING[person]} {place}', ends_in(''), ('write', (place, 1), letter), ['regular', ('subject', person)])
    for person in persons for place, letter in enumerate(ENDING[person])]
stem = [notice_er, copy_letter]

def by_heart(verb):
    return [Step(verb, reads(verb) + [((len(verb), 0), None), ((-1, 0), None)], ('write', (0, -1), ('known', verb)))] + \
        [Step(f'{person} {form(person, verb)} {place}', [((0, -1), ('known', verb))], ('write', (place, 1), letter), [('subject', person)])
         for person in PERSONS for place, letter in enumerate(form(person, verb))]

# The careful rule: a cue for each group of letters before -er that isn't “all”.
not_aller = {before: Step('not aller: ' + before, ends_in(before), ('hold', 'regular')) for before in
    [a for a in ALPHABET if a not in 'lgcyeé'] + [a + 'l' for a in ALPHABET if a not in 'leé'] + [a + 'll' for a in ALPHABET if a not in 'aeé']}
not_aller['?all'] = Step('not aller: ?all', [((-4, 0), name(0))] + ends_in('all'), ('hold', 'regular'))

def learn(known, new, *practice):
    """The work of these exercises. They have to come out right and practise every new step."""
    exercises = [ask(known, new, person, verb) for person, verb in practice]
    assert all(exercise.solved() for exercise in exercises)
    assert all(sum(exercise.times(step) for exercise in exercises) >= 1 for step in new)
    return float(sum(exercise.work() for exercise in exercises))

def all_of(verb, persons=PERSONS): return [(person, verb) for person in persons]

if __name__ == '__main__':
    etre, aller, tuer, parler = map(by_heart, ['être', 'aller', 'tuer', 'parler'])
    rule, base = stem + endings(PERSONS), subjects + etre
    some = lambda persons: stem + endings(persons)
    def show(what, *efforts): print(f'{what}: ' + ' + '.join(f'{effort:.0f}' for effort in efforts) + f' = {sum(efforts):.0f}, hardest {max(efforts):.0f}')

    first = learn([], base, *all_of('être'))
    show('être, regular', first, learn(base, rule, *all_of('tuer')))
    show('regular, être', learn([], subjects + rule, *all_of('tuer')), learn(subjects + rule, etre, *all_of('être')))
    show('être, regular singular, regular plural', first, learn(base, some(SINGULAR), *all_of('tuer', SINGULAR)),
        learn(base + some(SINGULAR), endings(PLURAL), *all_of('tuer', PLURAL)))
    show('être, regular plural, regular singular', first, learn(base, some(PLURAL), *all_of('tuer', PLURAL)),
        learn(base + some(PLURAL), endings(SINGULAR), *all_of('tuer', SINGULAR)))
    show('être, tuer by heart, parler by heart', first, learn(base, tuer, *all_of('tuer')), learn(base, parler, *all_of('parler')))
    show('plural with the stem rules in it, before and after the singular (not a DAG)', learn(base, some(PLURAL), *all_of('tuer', PLURAL)),
        learn(base + some(SINGULAR), some(PLURAL), *all_of('tuer', PLURAL)))
    print('The subjects or the stem rules alone answer some question:', any(ask([], part, *question).solved()
        for part in (subjects, subjects + stem) for question in all_of('être') + all_of('aller') + all_of('tuer')))

    print('\nWith the regular rule and aller both mastered, always right:',
        [person for person in PERSONS if ask(base + rule + aller, [], person, 'aller').solved()])
    print('What can come out for je aller:', sorted({''.join(last.get((place, 1), '') for place in range(6))
        for last in ask(base + rule + aller, [], 'je', 'aller').ends()}))

    def shortest(before):
        """A short verb with these letters before -er, which has to have a vowel."""
        word = before.replace('?', 'b')
        return (word if any(a in VOWELS for a in word) else 'a' + word if 'a' + word != 'all' else 'u' + word) + 'er'
    careful = [not_aller['u'], copy_letter] + endings(PERSONS)
    known = base + careful
    others = [step for before, step in not_aller.items() if before != 'u']
    print(f'\nCareful rule: {len(not_aller)} cues.')
    print('Learning it for stems in -u only:', round(learn(base, careful, *all_of('tuer'))))
    print('The other cues, one by one:', round(sum(learn(known, [step], ('il', shortest(before))) for before, step in not_aller.items() if before != 'u')))
    print('aller after that:', round(learn(known + others, aller, *all_of('aller'))))
    print('Everything mastered, all right:', all(ask(known + others + aller, [], person, verb).solved()
        for person in PERSONS for verb in ('être', 'aller', 'tuer', 'aimer', 'installer')))
