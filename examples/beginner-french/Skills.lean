import Verbs
import Helping
import Filling

/-! Skills for writing French verbs in the present tense, with a rule and its exception.

The infinitive is in row 0, one letter in each place, with the subject two places to the left of it. The answer goes in row 1. The
learner keeps the subject in mind, because its distance from the ending depends on the verb. What kind of verb it is gets noted over the
ending. “Ends in -er: regular” and “aller” compete for one place. Unless a skill also teaches that
“aller” isn't regular, the learner may write “je alle”. -/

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

/-- See these squares, and write a mark at the place that lies here. Everything is seen from the mark at (0, 0). -/
def write (sees : List (Site × Option (Sign Mark))) (place : Site) (sign : Sign Mark) (recalls : List (Sign Mark × Bool) := []) : Step Mark where
  sees := near sees
  recalls := recalls
  does := .write (nearTo sees place) sign

/-- Keep the subject in mind. -/
def subjects : List (Step Mark) := learned.map fun person =>
  { sees := near [((0, 0), some (.mark (.subject person)))], does := .hold (.mark (.subject person)) }

def keep (person : Person) : Sign Mark × Bool := (.mark (.subject person), true)

/-- These letters, from the given place on. -/
def reads (word : Word) (start : Int) : List (Site × Option (Sign Mark)) :=
  word.zipIdx.map fun (char, place) => ((start + place, 0), some (.mark (letter char)))

/-- “Ends in -er: a regular verb.” The place is that of the e. -/
def noticeEr : Step Mark := write (reads "er".toList 0 ++ [((2, 0), none)]) (0, -1) (.mark .regular)

/-- What comes before the ending is the stem. These are two steps for every letter. -/
def findStem : List (Step Mark) := [.regular, .stem].map fun note =>
  write [((0, 0), some (.name 0)), ((1, -1), some (.mark note))] (0, -1) (.mark .stem)

/-- Copy the stem. This is one step for every letter. -/
def copyLetter : Step Mark := write [((0, 0), some (.name 0)), ((0, -1), some (.mark .stem))] (0, 1) (.name 0)

/-- Write the endings under the -er. The place is that of the note over the e. -/
def endings : List (Step Mark) := learned.flatMap fun person => (ending person).zipIdx.map fun (char, place) =>
  write [((0, 0), some (.mark .regular))] ((place : Int), 2) (.mark (letter char)) [keep person]

/-- The rule for regular verbs, as it is usually taught. -/
def rule : List (Step Mark) := [noticeEr] ++ findStem ++ [copyLetter] ++ endings

/-- Recognize this verb by its letters, and know its forms by heart. The verb is noticed at the e in the ending, and the forms are written from the
note over it. -/
def byHeart (verb : Verb) : List (Step Mark) :=
  let start : Int := 2 - verb.infinitive.length
  write (reads verb.infinitive start ++ [((2, 0), none), ((start - 1, 0), none)]) (0, -1) (.mark (known verb.infinitive)) ::
    learned.flatMap fun person => (verb.form person).zipIdx.map fun (char, place) =>
      write [((0, 0), some (.mark (known verb.infinitive)))] (start + place, 2) (.mark (letter char)) [keep person]

/-- “It isn't regular if it is this verb.” The learner has already seen the -er, so what counts is the letters before it. -/
def irregular (verb : Verb) : Entry Mark :=
  let start : Int := 2 - verb.infinitive.length
  .limit ⟨noticeEr, near (reads (verb.infinitive.take (verb.infinitive.length - 2)) start ++ [((start - 1, 0), none)])⟩

/-! The rule and its exception. -/

def forms (verb : Verb) : Weights Question := learned.map fun person => ((person, verb), 1)

def before : List (Entry Mark) := steps subjects
def regular : List (Entry Mark) := steps rule
def aller : List (Entry Mark) := steps (byHeart .aller)

/-- The rule can be mastered on a regular verb. -/
theorem rule_masters : Masters subject before regular 14 (forms tuer) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- With the regular rule alone, the learner doesn't get “je vais” right. -/
theorem rule_alone (count : Nat) : ¬ Masters subject before regular count (forms .aller) :=
  not_masters subject ((.je, .aller), 1) (List.mem_map.mpr ⟨.je, by decide, rfl⟩) (List.replicate 14 0) (by decide +kernel) (by decide +kernel) count

/-- After the regular rule, it isn't enough to know “aller” by heart. The learner may still take it for a regular verb. -/
theorem forms_fail (count : Nat) : ¬ Masters subject (before ++ regular) aller count (forms .aller) :=
  not_masters subject ((.je, .aller), 1) (List.mem_map.mpr ⟨.je, by decide, rfl⟩) (1 :: List.replicate 13 0) (by decide +kernel) (by decide +kernel) count

/-- “Aller” can be mastered after the regular rule when the skill also teaches that it isn't regular. -/
theorem exception_masters : Masters subject (before ++ regular) (aller ++ [irregular .aller]) 14 (forms .aller) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rule helps with that skill. That “aller” isn't regular can only come up for a learner who knows the rule. -/
theorem rule_helps : Helps subject before regular (aller ++ [irregular .aller]) (forms .aller) :=
  .of_limit subject exception_masters (List.mem_append_right _ List.mem_cons_self) (by decide +kernel)

/-- Learning “aller” after the rule doesn't spoil “je tue”. -/
theorem rule_stays : ∀ pair ∈ forms tuer, EndsRight (before ++ regular ++ (aller ++ [irregular .aller])) (subject.right pair.1) 14 (subject.start pair.1) := by
  decide +kernel

/-- The other order works too. Then “aller” is learned as it is, and the rule comes with its exception. -/
theorem exception_first : Masters subject before aller 14 (forms .aller) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem rule_after : Masters subject (before ++ aller) (regular ++ [irregular .aller]) 14 (forms tuer ++ forms .aller) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- If “aller” is among the questions, the rule can't be learned after it without its exception. -/
theorem rule_after_fails (count : Nat) : ¬ Masters subject (before ++ aller) regular count (forms .aller) :=
  not_masters subject ((.je, .aller), 1) (List.mem_map.mpr ⟨.je, by decide, rfl⟩) (0 :: 1 :: List.replicate 12 0) (by decide +kernel) (by decide +kernel) count

/-- Learned apart, they need a skill after both that teaches the exception. -/
theorem joined : Masters subject (before ++ regular ++ aller) [irregular .aller] 14 (forms .aller) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Like `aller`, but the learner notices the verb only with the subject already in mind. -/
def late : List (Entry Mark) := steps <| match byHeart .aller with
  | notice :: forms => (learned.map fun person => { notice with recalls := [keep person] }) ++ forms
  | [] => []

/-- This can be mastered after the rule too. The learner first sees that the verb isn't regular, and later which forms it has. -/
theorem late_masters : Masters subject (before ++ regular) (late ++ [irregular .aller]) 14 (forms .aller) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Learning cost and maximum load: the rule and then “aller”, the other order, and “aller” noticed late. Calculated, not proved. -/
def costs : List (Rat × Nat) :=
  [(before, regular, forms tuer), (before ++ regular, aller ++ [irregular .aller], forms .aller), (before, aller, forms .aller),
    (before ++ aller, regular ++ [irregular .aller], forms tuer ++ forms .aller), (before ++ regular, late ++ [irregular .aller], forms .aller)].map fun part =>
    (learning subject part.1 part.2.1 14 part.2.2, load subject part.1 part.2.1 14 part.2.2)

#eval costs
#print axioms exception_masters
#print axioms rule_helps
#print axioms rule_alone
#print axioms forms_fail
end French
