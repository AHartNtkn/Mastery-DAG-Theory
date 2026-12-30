import Verbs
import Effort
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

/-- “It isn't regular if it is this verb.” The limit only lists what has to be seen besides the -er: the letters before it. -/
def irregular (verb : Verb) : Entry Mark :=
  let start : Int := 2 - verb.infinitive.length
  .limit ⟨noticeEr, near (reads (verb.infinitive.take (verb.infinitive.length - 2)) start ++ [((start - 1, 0), none)])⟩

/-! The rule and its exception. -/

def before : List (Entry Mark) := steps subjects
def regular : List (Entry Mark) := steps rule
def aller : List (Entry Mark) := steps (byHeart .aller)

/-- With these rules and limits, the learner always writes the right form of this verb after “je”, whatever they choose along the way. -/
def Right (all : List (Entry Mark)) (count : Nat) (verb : Verb) : Prop := EndsRight all (subject.right (.je, verb)) count (subject.start (.je, verb))

instance (all : List (Entry Mark)) (count : Nat) (verb : Verb) : Decidable (Right all count verb) := inferInstanceAs (Decidable (EndsRight ..))

/-- The regular rule gives “je tue”. -/
theorem rule_right : Right (before ++ regular) 14 tuer := by decide +kernel

/-- With the regular rule alone, the learner doesn't get “je vais” right. -/
theorem rule_alone (count : Nat) : ¬ Right (before ++ regular) count .aller :=
  not_right (List.replicate 14 0) (by decide +kernel) (by decide +kernel) count

/-- “Aller” is right for a learner who doesn't know the rule. -/
theorem forms_right : Right (before ++ aller) 14 .aller := by decide +kernel

/-- With the regular rule, it isn't enough to know “aller” by heart. The learner may still take it for a regular verb. This doesn't depend on which of the two
was learned first. -/
theorem forms_fail (count : Nat) : ¬ Right (before ++ regular ++ aller) count .aller :=
  not_right (1 :: List.replicate 13 0) (by decide +kernel) (by decide +kernel) count

/-- When the learner also knows that “aller” isn't regular, it comes out right, and so does “je tue”. -/
theorem exception_right : Right (before ++ regular ++ aller ++ [irregular .aller]) 14 .aller ∧ Right (before ++ regular ++ aller ++ [irregular .aller]) 14 tuer := by
  decide +kernel

/-- Like `aller`, but the learner notices the verb only with the subject already in mind. -/
def late : List (Entry Mark) := steps <| match byHeart .aller with
  | notice :: forms => (learned.map fun person => { notice with recalls := [keep person] }) ++ forms
  | [] => []

/-- This works too. The learner first sees that the verb isn't regular, and later which forms it has. -/
theorem late_right : Right (before ++ regular ++ late ++ [irregular .aller]) 14 .aller := by decide +kernel

end French
