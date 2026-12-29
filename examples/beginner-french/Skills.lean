import Verbs
import Effort
import Filling

/-! Skills for writing French verbs in the present tense, with a rule and its exception.

The infinitive is in row 0, one letter in each place, with the subject two places to the left of it. The answer goes in row 1. The
learner keeps the subject in mind, because its distance from the ending depends on the verb. What kind of verb it is gets noted over the
ending. So “ends in -er: regular” and “aller” compete for one place, and the exception wins, because the rule fits wherever “aller” does. -/

set_option autoImplicit false

namespace French

open Ink

inductive Mark where
  | subject (person : Person)
  | letter (letter : Char)
  /-- A note over the e of the ending: this is that verb. -/
  | known (verb : Word)
  /-- A note over the e of the ending: this verb is regular. -/
  | regular
  /-- A note over a letter: it belongs to the stem. -/
  | stem
deriving DecidableEq

open Mark

abbrev Question := Person × Verb

/-- A word, one letter in each place. -/
def row (word : Word) (height : Int) : Page Mark := word.zipIdx.map fun (char, place) => (((place : Int), height), letter char)

def subject : Subject Mark Question where
  page question := ((-2, 0), .subject question.1) :: row question.2.infinitive 0
  right question page :=
    let answer := question.2.form question.1
    (row answer 1).all (fun mark => page.at mark.1 = some mark.2) && page.at ((answer.length : Int), 1) = none

/-- To keep the checks quick, only “je”. -/
def learned : List Person := [.je]

/-! The skills. -/

/-- Keep the subject in mind. -/
def subjects : List (Step Mark) := learned.map fun person =>
  { sees := [((0, 0), some (.mark (.subject person)))], does := .hold (.mark (.subject person)) }

def keep (person : Person) : Sign Mark × Bool := (.mark (.subject person), true)

/-- These letters, from the given place on. -/
def reads (word : Word) (start : Int) : List (Site × Option (Sign Mark)) :=
  word.zipIdx.map fun (char, place) => ((start + place, 0), some (.mark (letter char)))

/-- “Ends in -er: a regular verb.” The place is that of the e. -/
def noticeEr : Step Mark := { sees := reads "er".toList 0 ++ [((2, 0), none)], does := .write (0, -1) (.mark .regular) }

/-- What comes before the ending is the stem. These are two steps for every letter. -/
def findStem : List (Step Mark) := [.regular, .stem].map fun note =>
  { sees := [((1, -1), some (.mark note)), ((0, 0), some (.name 0))], does := .write (0, -1) (.mark .stem) }

/-- Copy the stem. This is one step for every letter. -/
def copyLetter : Step Mark := { sees := [((0, -1), some (.mark .stem)), ((0, 0), some (.name 0))], does := .write (0, 1) (.name 0) }

/-- Write the endings under the -er. -/
def endings : List (Step Mark) := learned.flatMap fun person => (ending person).zipIdx.map fun (char, place) =>
  { sees := [((0, -1), some (.mark .regular))], recalls := [keep person], does := .write ((place : Int), 1) (.mark (letter char)) }

/-- The rule for regular verbs, as it is usually taught. -/
def rule : List (Step Mark) := [noticeEr] ++ findStem ++ [copyLetter] ++ endings

/-- Recognize this verb, and know its forms by heart. The place is that of the e in the ending. -/
def byHeart (verb : Verb) : List (Step Mark) :=
  let start : Int := 2 - verb.infinitive.length
  { sees := reads verb.infinitive start ++ [((2, 0), none), ((start - 1, 0), none)], does := .write (0, -1) (.mark (known verb.infinitive)) } ::
    learned.flatMap fun person => (verb.form person).zipIdx.map fun (char, place) =>
      { sees := [((0, -1), some (.mark (known verb.infinitive)))], recalls := [keep person], does := .write (start + place, 1) (.mark (letter char)) }

/-! The rule and its exception. -/

def forms (verb : Verb) : Weights Question := learned.map fun person => ((person, verb), 1)

/-- The rule can be mastered on a regular verb. -/
theorem rule_masters : Masters subject subjects rule 14 (forms tuer) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- “Aller” can be mastered after the regular rule, although the rule fits it too. -/
theorem exception_masters : Masters subject (subjects ++ rule) (byHeart .aller) 14 (forms .aller) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The other order works too. -/
theorem exception_first : Masters subject subjects (byHeart .aller) 14 (forms .aller) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem rule_after : Masters subject (subjects ++ byHeart .aller) rule 14 (forms tuer) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Learning “aller” after the rule doesn't spoil “je tue”. -/
theorem rule_stays : ∀ pair ∈ forms tuer, EndsRight (subjects ++ rule ++ byHeart .aller) (subject.right pair.1) 14 (subject.start pair.1) := by decide +kernel

/-- With the regular rule alone, the learner doesn't get “je vais” right. -/
theorem rule_alone (count : Nat) : ¬ Masters subject subjects rule count (forms .aller) :=
  not_masters subject ((.je, .aller), 1) (List.mem_map.mpr ⟨.je, by decide, rfl⟩) (List.replicate 14 0) (by decide +kernel) (by decide +kernel) count

/-- Like `byHeart` for “aller”, but the learner notices the verb only with the subject already in mind. -/
def late : List (Step Mark) := match byHeart .aller with
  | notice :: forms => (learned.map fun person => { notice with recalls := [keep person] }) ++ forms
  | [] => []

/-- This can be mastered before the rule is known. -/
theorem late_alone : Masters subject subjects late 14 (forms .aller) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- It can't be mastered after the rule. Before the learner has the subject in mind, only the rule fits, and it can be used first. -/
theorem late_fails (count : Nat) : ¬ Masters subject (subjects ++ rule) late count (forms .aller) :=
  not_masters subject ((.je, .aller), 1) (List.mem_map.mpr ⟨.je, by decide, rfl⟩) (1 :: List.replicate 13 0) (by decide +kernel) (by decide +kernel) count

/-- Learning cost and maximum load: the rule and then “aller”, and the other order. Calculated, not proved. -/
def costs : List (Rat × Nat) :=
  [(subjects, rule, tuer), (subjects ++ rule, byHeart .aller, .aller), (subjects, byHeart .aller, .aller), (subjects ++ byHeart .aller, rule, tuer)].map fun part =>
    (learning subject part.1 part.2.1 [] 14 (forms part.2.2), load subject part.1 part.2.1 [] 14 (forms part.2.2))

#eval costs
#print axioms exception_masters
#print axioms rule_alone
#print axioms late_fails
end French
