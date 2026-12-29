import Skills

/-! The verbs in different orders, for all the subjects. In every order, all forms of “être”, “aller”, “tuer” and “parler” come out right in the end.

These numbers are calculated and not proved. What runs is the fast way in `Quick.lean`, which is proved to give the numbers of
`Effort.lean`. A proof of the numbers themselves would take the checker much too long. -/

set_option autoImplicit false

namespace French

open Ink

/-- A skill for these subjects, with its questions. -/
abbrev Skill := List (Entry Mark) × Weights Question

def knowing (verb : Verb) (persons : List Person) : Skill := (steps (subjects persons ++ byHeart verb persons), forms verb persons)
def ruling (persons : List Person) : Skill := (steps (subjects persons ++ rule persons), forms tuer persons)
/-- The skill also teaches that “aller” isn't regular. If it is about the rule, it needs questions about “aller” for that, with subjects that are known. -/
def Skill.withException (skill : Skill) (asked : List Person := []) : Skill := (skill.1 ++ [irregular .aller], skill.2 ++ forms .aller asked)

def singular : List Person := [.je, .tu, .il]
def plural : List Person := [.nous, .vous, .ils]

def parler : Verb := .regular ⟨"parl".toList, by decide +kernel⟩

/-- Each skill can be mastered after the ones before it, and at the end the learner gets every form right. -/
def works (order : List Skill) : Bool :=
  (order.zipIdx.all fun (skill, place) => decide (Masters subject ((order.take place).flatMap (·.1)) skill.1 40 skill.2)) &&
    [Verb.etre, .aller, tuer, parler].all fun verb => decide (Answers subject (order.flatMap (·.1)) 40 (forms verb persons))

/-- The learning cost of each skill, and the maximum load. -/
def numbers (order : List Skill) : List Rat × Nat :=
  let parts : List (List (Entry Mark) × Skill) := order.zipIdx.map fun (skill, place) => ((order.take place).flatMap (·.1), skill)
  (parts.map fun (known, skill) => learning subject known skill.1 40 skill.2, highest (parts.map fun (known, skill) => load subject known skill.1 40 skill.2))

def allEtre : Skill := knowing .etre persons
def allRegular : Skill := ruling persons
def allAller : Skill := (knowing .aller persons).withException

def orders : List (List Skill) := [
  [allEtre, allRegular, allAller],
  [allRegular, allEtre, allAller],
  [allEtre, knowing .aller persons, (ruling persons).withException persons],
  [allEtre, ruling singular, ruling plural, allAller],
  [allEtre, ruling plural, ruling singular, allAller],
  [knowing .etre singular, ruling singular, ruling plural, knowing .etre plural, (knowing .aller singular).withException, (knowing .aller plural).withException],
  [knowing .etre singular, knowing .aller singular, (ruling singular).withException singular, ruling plural, knowing .etre plural, (knowing .aller plural).withException]]

#guard orders.all works
#guard orders.map numbers = [
  ([289 / 2, 21457 / 216, 299 / 2], 19),
  ([12065 / 108, 271 / 2, 299 / 2], 19),
  ([289 / 2, 289 / 2, 22537 / 216], 15),
  ([289 / 2, 60103 / 1296, 207 / 4, 299 / 2], 19),
  ([289 / 2, 100019 / 1296, 187 / 8, 299 / 2], 19),
  ([57, 60103 / 1296, 927 / 16, 83, 117 / 2, 91], 17),
  ([57, 107 / 2, 66583 / 1296, 927 / 16, 83, 91], 13)]

/-! Just one verb. -/

/-- Knowing “tuer” or “parler” by heart costs more than the rule, or “aller”. -/
def oneVerb (verb : Verb) : Rat := learning subject allEtre.1 (knowing verb persons).1 40 (forms verb persons)
#guard [tuer, parler].map oneVerb = [281 / 2, 489 / 2]

def someSubjects : List Person := [.je, .tu, .il, .ils]

/-- “Aller” only for these subjects. The learner has to see the subject to know that the verb isn't regular. -/
def partly : List (Entry Mark) :=
  let sees (person : Person) : List (Site × Option (Sign Mark)) := [((-5, 0), some (.mark (.subject person)))]
  match irregular .aller, byHeart .aller someSubjects with
  | .limit limit, notice :: forms =>
      steps (someSubjects.map fun person => { notice with sees := sees person ++ notice.sees }) ++ steps forms ++
        someSubjects.map fun person => .limit { limit with sees := sees person ++ limit.sees }
  | _, _ => []
#guard works [allEtre, allRegular, (partly, forms .aller someSubjects)]
#guard learning subject (allEtre.1 ++ allRegular.1) partly 40 (forms .aller someSubjects) = 126

/-- “Manger” is regular but for “nous mangeons”. -/
def manger : Subject Mark Person where
  page person := ask person "manger".toList
  right person := Answered ("mang".toList ++ (if person = .nous then "e".toList else []) ++ ending person)
instance : manger.Reads := ⟨fun _ _ _ alike => by simp only [manger, Answered, alike.seen]⟩

/-- Write “-geons” and not “-gons”. -/
def geons : List (Entry Mark) :=
  let after : List (Site × Option (Sign Mark)) := [((-1, 0), some (.mark (.letter 'g')))]
  steps ("eons".toList.zipIdx.map fun (char, place) =>
    { sees := ((0, -1), some (.mark .regular)) :: after, recalls := [keep .nous], does := .write ((place : Int), 1) (.mark (.letter char)) }) ++
    (endings [.nous]).map fun rule => .limit ⟨rule, after⟩
#guard Masters manger (allEtre.1 ++ allRegular.1) geons 40 [(.nous, 1)]
#guard learning manger (allEtre.1 ++ allRegular.1) geons 40 [(.nous, 1)] = 3113 / 64
#guard Answers manger (allEtre.1 ++ allRegular.1 ++ geons) 40 (persons.map (·, 1))

end French
