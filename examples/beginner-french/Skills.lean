import Verbs
import Helping
import Quick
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

/-- The verb with its subject. -/
def ask (person : Person) (infinitive : Word) : Page Mark := ((-2, 0), .subject person) :: row infinitive 0

/-- This is the answer, with nothing after it. -/
def Answered (answer : Word) (page : Page Mark) : Bool :=
  (row answer 1).all (fun mark => page.at mark.1 = some mark.2) && page.at ((answer.length : Int), 1) = none

def subject : Subject Mark Question where
  page question := ask question.1 question.2.infinitive
  right question := Answered (question.2.form question.1)
instance : subject.Reads := ⟨fun _ _ _ alike => by simp only [subject, Answered, alike.seen]⟩

/-! The skills. Each one is for some of the subjects. -/

/-- Keep the subject in mind. -/
def subjects (persons : List Person) : List (Step Mark) := persons.map fun person =>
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
def endings (persons : List Person) : List (Step Mark) := persons.flatMap fun person => (ending person).zipIdx.map fun (char, place) =>
  { sees := [((0, -1), some (.mark .regular))], recalls := [keep person], does := .write ((place : Int), 1) (.mark (letter char)) }

/-- The rule for regular verbs, as it is usually taught. -/
def rule (persons : List Person) : List (Step Mark) := [noticeEr] ++ findStem ++ [copyLetter] ++ endings persons

/-- Recognize this verb, and know its forms by heart. The place is that of the e in the ending. -/
def byHeart (verb : Verb) (persons : List Person) : List (Step Mark) :=
  let start : Int := 2 - verb.infinitive.length
  { sees := reads verb.infinitive start ++ [((2, 0), none), ((start - 1, 0), none)], does := .write (0, -1) (.mark (known verb.infinitive)) } ::
    persons.flatMap fun person => (verb.form person).zipIdx.map fun (char, place) =>
      { sees := [((0, -1), some (.mark (known verb.infinitive)))], recalls := [keep person], does := .write (start + place, 1) (.mark (letter char)) }

/-- “It isn't regular if it is this verb.” The learner has already seen the -er, so what counts is the letters before it. -/
def irregular (verb : Verb) : Entry Mark :=
  let start : Int := 2 - verb.infinitive.length
  .limit ⟨noticeEr, reads (verb.infinitive.take (verb.infinitive.length - 2)) start ++ [((start - 1, 0), none)]⟩

/-- One question for each of these subjects. -/
def forms (verb : Verb) (persons : List Person) : Weights Question := persons.map fun person => ((person, verb), 1)

/-! The rule and its exception, for “je”. [Orders.lean](Orders.lean) has all the subjects. -/

def je : List Person := [.je]
def before : List (Entry Mark) := steps (subjects je)
def regular : List (Entry Mark) := steps (rule je)
def aller : List (Entry Mark) := steps (byHeart .aller je)

/-- The rule can be mastered on a regular verb. -/
theorem rule_masters : Masters subject before regular 14 (forms tuer je) := by decide +kernel

/-- With the regular rule alone, the learner doesn't get “je vais” right. -/
theorem rule_alone (count : Nat) : ¬ Masters subject before regular count (forms .aller je) :=
  not_masters subject ((.je, .aller), 1) (List.mem_map.mpr ⟨.je, by decide, rfl⟩) (List.replicate 14 0) (by decide +kernel) (by decide +kernel) count

/-- After the regular rule, it isn't enough to know “aller” by heart. The learner may still take it for a regular verb. -/
theorem forms_fail (count : Nat) : ¬ Masters subject (before ++ regular) aller count (forms .aller je) :=
  not_masters subject ((.je, .aller), 1) (List.mem_map.mpr ⟨.je, by decide, rfl⟩) (1 :: List.replicate 13 0) (by decide +kernel) (by decide +kernel) count

/-- “Aller” can be mastered after the regular rule when the skill also teaches that it isn't regular. -/
theorem exception_masters : Masters subject (before ++ regular) (aller ++ [irregular .aller]) 14 (forms .aller je) := by decide +kernel

/-- The rule helps with that skill. That “aller” isn't regular can only come up for a learner who knows the rule. -/
theorem rule_helps : Helps subject before regular (aller ++ [irregular .aller]) (forms .aller je) :=
  .of_limit subject exception_masters (List.mem_append_right _ List.mem_cons_self) (by decide +kernel)

/-- Learning “aller” after the rule doesn't spoil “je tue”. -/
theorem rule_stays : ∀ pair ∈ forms tuer je, EndsRight (before ++ regular ++ (aller ++ [irregular .aller])) (subject.right pair.1) 14 (subject.start pair.1) := by
  decide +kernel

/-- The other order works too. Then “aller” is learned as it is, and the rule comes with its exception. -/
theorem exception_first : Masters subject before aller 14 (forms .aller je) := by decide +kernel
theorem rule_after : Masters subject (before ++ aller) (regular ++ [irregular .aller]) 14 (forms tuer je ++ forms .aller je) := by decide +kernel

/-- If “aller” is among the questions, the rule can't be learned after it without its exception. -/
theorem rule_after_fails (count : Nat) : ¬ Masters subject (before ++ aller) regular count (forms .aller je) :=
  not_masters subject ((.je, .aller), 1) (List.mem_map.mpr ⟨.je, by decide, rfl⟩) (0 :: 1 :: List.replicate 12 0) (by decide +kernel) (by decide +kernel) count

/-- Learned apart, they need a skill after both that teaches the exception. -/
theorem joined : Masters subject (before ++ regular ++ aller) [irregular .aller] 14 (forms .aller je) := by decide +kernel

/-- Like `aller`, but the learner notices the verb only with the subject already in mind. -/
def late : List (Entry Mark) := steps <| match byHeart .aller je with
  | notice :: forms => (je.map fun person => { notice with recalls := [keep person] }) ++ forms
  | [] => []

/-- This can be mastered after the rule too. The learner first sees that the verb isn't regular, and later which forms it has. -/
theorem late_masters : Masters subject (before ++ regular) (late ++ [irregular .aller]) 14 (forms .aller je) := by decide +kernel

/-- Learning cost and maximum load: the rule and then “aller”, the other order, and “aller” noticed late. -/
theorem costs : [(before, regular, forms tuer je), (before ++ regular, aller ++ [irregular .aller], forms .aller je), (before, aller, forms .aller je),
    (before ++ aller, regular ++ [irregular .aller], forms tuer je ++ forms .aller je), (before ++ regular, late ++ [irregular .aller], forms .aller je)].map (fun part =>
      (learning subject part.1 part.2.1 14 part.2.2, load subject part.1 part.2.1 14 part.2.2)) = [(12091 / 432, 9), (69 / 2, 17), (59 / 2, 13), (14251 / 432, 9), (36, 14)] := by work_out

end French
