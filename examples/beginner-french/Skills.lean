import Verbs
import Effort
import Filling

/-! Skills for writing French verbs in the present tense, and what goes wrong when a rule has an exception.

The infinitive is in row 0, one letter in each place, with the subject two places to the left of it. The answer goes in row 1. The
learner keeps the subject in mind, because its distance from the ending depends on the verb.

The regular rule cannot be combined with “aller” (`no_exception`). It can when its cues rule out “aller”, which takes a cue for
every letter that could stand where “aller” has another. -/

set_option autoImplicit false

namespace French

open Ink

inductive Mark where
  | subject (person : Person)
  | letter (letter : Char)
  /-- A note over the first letter: this is that verb. -/
  | known (verb : Word)
  /-- Held in mind: this verb is regular. -/
  | regular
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

/-! The skills. -/

/-- Keep the subject in mind. -/
def subjects : List (Step Mark) := persons.map fun person =>
  { sees := [((0, 0), some (.mark (.subject person)))], does := .hold (.mark (.subject person)) }

def keep (person : Person) : Sign Mark × Bool := (.mark (.subject person), true)

/-- These letters, from the given place on. -/
def reads (word : Word) (start : Int) : List (Site × Option (Sign Mark)) :=
  word.zipIdx.map fun (char, place) => ((start + place, 0), some (.mark (letter char)))

/-- The word ends in -er, and in these letters before that. The place is that of the e. -/
def endsIn (before : Word) : List (Site × Option (Sign Mark)) := reads (before ++ "er".toList) (-(before.length : Int)) ++ [((2, 0), none)]

/-- “Ends in -er: a regular verb.” -/
def noticeEr : Step Mark := { sees := endsIn [], does := .hold (.mark .regular) }

/-- Copy a letter, unless it is one of the last two. This is one step for every letter. -/
def copyLetter : Step Mark where
  sees := [((0, 0), some (.name 0)), ((1, 0), some (.name 1)), ((2, 0), some (.name 2)), ((0, -1), none)]
  recalls := [(.mark .regular, true)]
  does := .write (0, 1) (.name 0)

/-- Write the endings for these subjects under the -er. -/
def endings (persons : List Person) : List (Step Mark) := persons.flatMap fun person => (ending person).zipIdx.map fun (char, place) =>
  { sees := endsIn [], recalls := [(.mark .regular, true), keep person], does := .write ((place : Int), 1) (.mark (letter char)) }

/-- The rule for regular verbs, as it is usually taught. -/
def rule : List (Step Mark) := [noticeEr, copyLetter] ++ endings persons

/-- Recognize this verb, and know its forms by heart. -/
def byHeart (verb : Verb) : List (Step Mark) :=
  { sees := reads verb.infinitive 0 ++ [(((verb.infinitive.length : Int), 0), none), ((-1, 0), none)], does := .write (0, -1) (.mark (known verb.infinitive)) } ::
    persons.flatMap fun person => (verb.form person).zipIdx.map fun (char, place) =>
      { sees := [((0, -1), some (.mark (known verb.infinitive)))], recalls := [keep person], does := .write ((place : Int), 1) (.mark (letter char)) }

/-! The exception. -/

theorem not_solved {all : List (Step Mark)} {question : Question} {work : Work Mark} (reaches : Reaches all (subject.start question) work)
    (wrong : ∀ last, (∀ site mark, work.page.at site = some mark → last.at site = some mark) → ¬ subject.right question last) :
    ¬ Solves subject all question := by
  rintro ⟨count, ends⟩
  have from_ : ∀ {now last}, Reaches all now last → ∀ count, EndsRight all (subject.right question) count now →
      ∃ count, EndsRight all (subject.right question) count last := by
    intro now last reaches
    induction reaches with
    | refl => exact fun count ends => ⟨count, ends⟩
    | step can _ ih =>
      intro count ends
      cases count with
      | zero => rw [ends.1] at can; cases can
      | succ count => exact ih count (ends.2 _ can)
  obtain ⟨count, ends⟩ := from_ reaches count ends
  have stays : ∀ {count now}, EndsRight all (subject.right question) count now →
      (∀ site mark, work.page.at site = some mark → now.page.at site = some mark) → False := by
    intro count
    induction count with
    | zero => exact fun ends keeps => wrong _ keeps ends.2
    | succ count ih =>
      intro now ends keeps
      cases here : options all now with
      | nil => exact wrong _ keeps (ends.1 here)
      | cons act rest =>
        have can : act ∈ options all now := by simp [here]
        exact ih (ends.2 act can) fun site mark there => marks_stay can (keeps site mark there)
  exact stays ends fun _ _ here => here

/-- With the regular rule mastered, nothing that is learned before or after it makes the learner always write “je vais” and not
start on “je alle”. The same holds for “tu vas”, “il va” and “ils vont”. -/
theorem no_exception {all : List (Step Mark)} (notice : noticeEr ∈ all) (copy : copyLetter ∈ all) {person : Person}
    (irregular : person ∈ [Person.je, .tu, .il, .ils]) : ¬ Solves subject all (person, .aller) := by
  let start := subject.start (person, .aller)
  let first : Act Mark := ⟨[], .held .regular⟩
  let second : Act Mark := ⟨[], .written (0, 1) (letter 'a')⟩
  have one : first ∈ noticeEr.acts start := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at irregular
    rcases irregular with rfl | rfl | rfl | rfl <;> decide +kernel
  have two : second ∈ copyLetter.acts (start.after first) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at irregular
    rcases irregular with rfl | rfl | rfl | rfl <;> decide +kernel
  refine not_solved (.step (mem_options.mpr ⟨_, notice, one⟩) (.step (mem_options.mpr ⟨_, copy, two⟩) .refl)) fun last keeps right => ?_
  have wrong : last.at (0, 1) = some (letter 'a') := keeps _ _ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at irregular
    rcases irregular with rfl | rfl | rfl | rfl <;> decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at irregular
  rcases irregular with rfl | rfl | rfl | rfl <;>
    simp [subject, Verb.form, allerForm, row, wrong] at right

/-- The rule by itself is right for “je tue”, “tu tues” and “il tue”. -/
theorem rule_right : ∀ person ∈ [Person.je, .tu, .il], Solves subject (subjects ++ rule) (person, tuer) := fun person member =>
  ⟨6, (by decide +kernel : ∀ person ∈ [Person.je, .tu, .il], EndsRight (subjects ++ rule) (subject.right (person, tuer)) 6 (subject.start (person, tuer))) person member⟩

/-! Ruling the exception out. -/

/-- The word doesn't end in “aller”, going by its last letters before -er. Each cue names a letter where “aller” has another one, or has
some letter before the a. Letters that no plain stem has there are left out. -/
def notAller : List (Step Mark) :=
  ((alphabet.filter (· ∉ "lgcyeé".toList)).map (endsIn [·]) ++ (alphabet.filter (· ∉ "leé".toList)).map (endsIn [·, 'l']) ++
    (alphabet.filter (· ∉ "aeé".toList)).map (endsIn [·, 'l', 'l']) ++ [((-4, 0), some (.name 0)) :: endsIn "all".toList]).map
      fun sees => { sees := sees, does := .hold (.mark .regular) }

/-- The regular rule with these cues in place of “ends in -er”. -/
def carefulRule : List (Step Mark) := notAller ++ copyLetter :: endings persons

/-- It takes this many steps to say when the rule applies, where the usual rule has one. -/
theorem many_cues : notAller.length = 100 := by decide +kernel

/-- Then the learner always gets “il va” right with the regular rule mastered too. -/
theorem careful_right : Solves subject (subjects ++ carefulRule ++ byHeart .aller) (.il, .aller) := ⟨4, by decide +kernel⟩

#print axioms no_exception
#print axioms rule_right
#print axioms careful_right
end French
