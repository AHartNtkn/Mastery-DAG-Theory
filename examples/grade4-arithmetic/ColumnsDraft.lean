import SubtractingEffort
import Carrying

/-! The three edges to column subtraction help in the full draft DAG too.

Whether an edge helps depends only on what the learner knows before the later skill, and that is what the skills before it teach. So it is
enough to write down those skills. `draft` has column subtraction and all six skills that come before it in `DAG.md`, with the same prerequisites. The
rest of the draft can't change the result, unless a new skill comes before column subtraction.

`SubtractingEffort.lean` proves the same edges for a learner who can't add. Here the learner also knows the digit places, the digit sums and
column addition. The edges still help because each of those rules looks for a mark that only comes with a question about places or addition.
For the digit sums that takes a note over each column that its digits are to be added. Without it, a learner who sees 8 over 3 in a
subtraction can start to add them (`loose_adds`).

The digit places and the digit sums can be mastered on the questions given here. For column addition that was only checked by running all 38 questions,
and it isn't proved. The three edges don't depend on it.

A borrowed ten and a carried ten are different marks here. If they looked the same, the learner would have to tell them apart in some other
way.

Checking this takes a few minutes with the files that it imports. `build.sh` leaves it out. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Ink.ColumnsDraft

open Subtracting SubtractingEffort Mark Mastery

/-! The skills that come before, apart from the ones for subtraction. -/

/-- Point to the digit in the named place, up to the millions, by writing it below. A place to the left of the number has a 0. -/
def places : List (Step Mark) := (List.range 7).flatMap fun place : Nat =>
  see [((0, 0), some (asked place)), ((-1 - (place : Int), 0), none)] (0, 1) (digit 0) ::
    (List.range 10).map fun value => see [((0, 0), some (asked place)), ((-1 - (place : Int), 0), some (digit value))] (0, 1) (digit value)

/-- In a column with a note that it is to be added, 7 over 8 gives 15, and so on for every two digits. -/
def sums : List (Step Mark) := (List.range 10).flatMap fun first => (List.range 10).map fun second =>
  see [((0, 0), some (digit first)), ((0, 1), some (digit second)), ((0, -2), some adding)] (0, 2) (sum (first + second))

/-- The learner sees the plus sign and notes over each column that it is to be added. Then they work from the right, as in `ColumnAddition.lean`. -/
def columns : List (Step Mark) :=
  [see [((0, 0), some plus)] (-1, -2) adding, see [((0, 0), some plus)] (-1, -1) (carry 0), see [((0, -1), some (carry 1)), ((0, 0), none)] (0, 3) (digit 1)] ++
  (List.range 10).map (fun value => see [((0, 0), some adding), ((-1, 2), some (digit value))] (-1, 0) adding) ++
  (List.range 19).flatMap fun value => (List.range 2).flatMap fun carried =>
    [see [((0, 2), some (sum value)), ((0, -1), some (carry carried))] (0, 3) (digit ((value + carried) % 10)),
      see [((0, 2), some (sum value)), ((0, -1), some (carry carried))] (-1, -1) (carry ((value + carried) / 10))]

/-- What the learner knows in addition. -/
def extra : List (Step Mark) := places ++ sums ++ columns

/-- A mark that only comes with a question about places or addition. -/
def Added : Mark → Prop
  | plus | adding | sum _ | carry _ | asked _ => True
  | _ => False

instance : DecidablePred Added := fun mark => by cases mark <;> simp only [Added] <;> infer_instance

/-- Every rule for places or addition looks for such a mark. -/
theorem extra_looks : ∀ step ∈ extra, Looks Added step := by
  intro step member
  simp only [extra, places, sums, columns, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (⟨place, _, rfl | ⟨_, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩) | ((rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl | rfl⟩ <;> simp [Looks, see, Added]

/-- No rule for subtraction writes one. -/
theorem rules_plain {step : Step Mark} (member : step ∈ inSteps) : Plain Added step := by
  rcases inSteps_rule step member with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ <;>
    rintro mark (⟨_, same⟩ | same) <;> simp [firstLent, keep, oneLess, fromZero, lend, lendNine, Subtracting.take, takeNine, difference, see] at same <;> simp [← same.2, Added]

/-- Nor do they look for one, so they are other rules. -/
theorem extra_apart : ∀ step ∈ extra, step ∉ inSteps := by
  intro step member there
  obtain ⟨look, seen, mark, same, added⟩ := extra_looks step member
  rcases inSteps_rule step there with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ <;>
    simp [firstLent, keep, oneLess, fromZero, lend, lendNine, Subtracting.take, takeNine, difference, see] at seen <;>
    first | (rcases seen with rfl | rfl <;> simp at same <;> simp [← same, Added] at added) | (subst seen; simp at same; simp [← same, Added] at added)

/-- A column subtraction shows only digits and a minus sign. -/
theorem page_clean (problem : Problem) : ∀ item ∈ page problem, ¬ Added item.2 := by
  intro item member
  simp only [page, givenSites, List.mem_filterMap, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false, Option.map_eq_some_iff] at member
  obtain ⟨place, rfl | ⟨column, few, rfl | rfl⟩, mark, here, rfl⟩ := member
  · cases (show some minus = some mark from here); exact id
  · cases (top_cell few).symm.trans here; exact id
  · cases (bottom_cell few).symm.trans here; exact id

/-! The questions. -/

inductive Asked where
  /-- A subtraction, as in `SubtractingEffort.lean`. -/
  | subtraction (question : SubtractingEffort.Question)
  /-- The digit in a place of a number. The digits are given units first. -/
  | place (digits : List Nat) (place : Nat)
  | digits (first second : Nat)
  /-- An addition, column by column from the right. -/
  | add (columns : List (Nat × Nat))

def number (digits : List Nat) : Nat := digits.foldr (fun digit rest => digit + 10 * rest) 0

def subject : Subject Mark Asked where
  page
    | .subtraction question => SubtractingEffort.subject.page question
    | .place digits place => ((0, 0), asked place) :: digits.mapIdx fun column value => ((-1 - (column : Int), 0), digit value)
    | .digits first second => [((0, 0), digit first), ((0, 1), digit second), ((0, -2), adding)]
    | .add columns => ((0, 0), plus) :: (columns.mapIdx fun column (first, second) => [(site column 0, digit first), (site column 1, digit second)]).flatten
  right
    | .subtraction question, page => SubtractingEffort.subject.right question page
    | .place digits place, page => page.at (0, 1) = some (digit (digits.getD place 0))
    | .digits first second, page => page.at (0, 2) = some (sum (first + second))
    | .add columns, page =>
      let answer := number (columns.map (·.1)) + number (columns.map (·.2))
      (List.range (columns.length + 1)).all fun column => page.at (site column 3) =
        if column < columns.length ∨ answer / 10 ^ column ≠ 0 then some (digit (answer / 10 ^ column % 10)) else none

def placeQuestions : Weights Asked := (List.range 7).flatMap fun place =>
  let low := (List.range place).map (· + 1)
  (.place low place, 1) :: (List.range 10).map fun value => (.place (low ++ [value, 4]) place, 1)
def sumQuestions : Weights Asked := (List.range 10).flatMap fun first => (List.range 10).map fun second => (.digits first second, 1)

/-- Two digits with this sum. -/
def pair (value : Nat) : Nat × Nat := (min value 9, value - min value 9)

/-- For every sum, a question where no carry comes in and one where it comes in from 5 + 5. -/
def addQuestions : Weights Asked := (List.range 19).flatMap fun value => [(.add [pair value], 1), (.add [(5, 5), pair value], 1)]

/-- The finished pages. -/
def final : Asked → Page Mark
  | .place digits place => ((0, 1), digit (digits.getD place 0)) :: subject.page (.place digits place)
  | .digits first second => ((0, 2), sum (first + second)) :: subject.page (.digits first second)
  | question => subject.page question

theorem places_masters : Masters subject [] (steps places) 1 placeQuestions := .of subject (final := final) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem sums_masters : Masters subject [] (steps sums) 1 sumQuestions := .of subject (final := final) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! The DAG. -/

inductive Skill where
  | digitPlaces
  | digitSums
  | columnAddition
  | digitDifferences
  | withoutBorrowing
  | borrowing
  | columnSubtraction
deriving DecidableEq

/-- What comes before each skill in `DAG.md`, with everything that comes before that. -/
def Skill.before : Skill → List Skill
  | .digitPlaces | .digitSums => []
  | .columnAddition => [.digitPlaces, .digitSums]
  | .digitDifferences => [.digitSums]
  | .withoutBorrowing => [.digitPlaces, .digitSums, .columnAddition, .digitDifferences]
  | .borrowing => [.digitPlaces, .digitSums, .columnAddition, .digitDifferences, .withoutBorrowing]
  | .columnSubtraction => [.digitPlaces, .digitSums, .columnAddition, .digitDifferences, .withoutBorrowing, .borrowing]

def tasks : Unit → Asked → Prop := fun _ question => ∃ problem, question = .subtraction (.subtract problem)

/-- The order of the list doesn't matter. The skills for subtraction are listed first to fit `needs_carries`. -/
def draft : Course (learner subject tasks) Skill where
  dag := {
    vertices := [.digitDifferences, .withoutBorrowing, .borrowing, .columnSubtraction, .digitPlaces, .digitSums, .columnAddition]
    nodup := by decide
    before := fun one other => one ∈ other.before
    ends := by intro one other _; cases one <;> cases other <;> simp
    irrefl := by intro one; cases one <;> simp [Skill.before]
    trans := by intro one other third; cases one <;> cases other <;> cases third <;> simp [Skill.before] }
  part := fun
    | .digitPlaces => steps places
    | .digitSums => steps sums
    | .columnAddition => steps columns
    | .digitDifferences => steps differences
    | .withoutBorrowing => steps Subtracting.withoutBorrowing
    | .borrowing => steps Subtracting.borrowing
    | .columnSubtraction => steps borrowingFromZero
  anchor _ := .columnSubtraction
  taught _ := by simp
  writing := ()

instance (first second : Skill) : Decidable (draft.dag.before first second) := inferInstanceAs (Decidable (first ∈ second.before))

/-- For subtraction, the same questions as in `SubtractingEffort.lean`. -/
def asked (weights : Weights SubtractingEffort.Question) : Weights Asked := weights.map fun pair => (.subtraction pair.1, pair.2)

def questions : Skill → Weights Asked
  | .digitPlaces => placeQuestions
  | .digitSums => sumQuestions
  | .columnAddition => addQuestions
  | .digitDifferences => asked facts
  | .withoutBorrowing => asked (each easy)
  | .borrowing => asked (each borrows)
  | .columnSubtraction => asked (each problems)

/-- What can't be done without a skill for subtraction by a learner who can't add, can't be done without it by one who can. -/
theorem needs_still {known first second : List (Step Mark)} {some_ : List Problem} (rules : ∀ step ∈ known ++ first ++ second, step ∈ inSteps)
    (small : Needs SubtractingEffort.subject (steps known) (steps first) (steps second) (each some_)) :
    Needs subject (steps known ++ steps extra) (steps first) (steps second) (asked (each some_)) := by
  refine (needs_among SubtractingEffort.subject subject .subtraction (fun _ => rfl) fun _ => rfl).mpr ((needs_carries _ extra_looks ?_ ?_).mpr small)
  · intro step member
    exact rules_plain (rules step (by simpa only [← steps_append, mem_steps] using member))
  · intro pair member
    obtain ⟨problem, _, rfl⟩ := List.mem_map.mp member
    exact page_clean problem

/-- The digit differences help with subtracting without borrowing. -/
theorem edge_differences : EdgeHelps draft questions .digitDifferences .withoutBorrowing := by
  refine ⟨⟨by decide, by rintro ⟨middle, one, two⟩; cases middle <;> revert one two <;> decide⟩, .inl ?_⟩
  have := needs_still (known := []) (fun step member => by simp only [List.nil_append, List.mem_append, inSteps] at member ⊢; simp [member]) needs_differences
  rwa [show knownWithout draft .digitDifferences .withoutBorrowing = steps [] ++ steps extra by
    simp [knownWithout, draft, Skill.before, extra, steps_append]; rfl]

/-- Subtracting without borrowing helps with borrowing. -/
theorem edge_without : EdgeHelps draft questions .withoutBorrowing .borrowing := by
  refine ⟨⟨by decide, by rintro ⟨middle, one, two⟩; cases middle <;> revert one two <;> decide⟩, .inl ?_⟩
  have := needs_still (fun step member => by simp only [List.mem_append, inSteps] at member ⊢; simp [member]) needs_without
  rwa [show knownWithout draft .withoutBorrowing .borrowing = steps differences ++ steps extra by
    simp [knownWithout, draft, Skill.before, extra, steps_append]]

/-- Borrowing helps with column subtraction. -/
theorem edge_borrowing : EdgeHelps draft questions .borrowing .columnSubtraction := by
  refine ⟨⟨by decide, by rintro ⟨middle, one, two⟩; cases middle <;> revert one two <;> decide⟩, .inl ?_⟩
  have := needs_still (fun step member => by simp only [List.mem_append, inSteps] at member ⊢; simp [member]) needs_borrowing
  rwa [show knownWithout draft .borrowing .columnSubtraction = steps (differences ++ Subtracting.withoutBorrowing) ++ steps extra by
    simp [knownWithout, draft, Skill.before, extra, steps_append]]

/-! With these rules, two other edges between the skills of `draft` don't help. -/

/-- Column addition doesn't help with subtracting without borrowing, because none of its rules is ever used in a subtraction. That it is familiar to
work in columns from the right doesn't count, because no rule says so by itself. -/
theorem addition_no_help : ¬ EdgeHelps draft questions .columnAddition .withoutBorrowing := by
  rintro ⟨_, helps⟩
  rw [show knownWithout draft .columnAddition .withoutBorrowing = steps differences ++ steps (places ++ sums) by
    simp [knownWithout, draft, Skill.before, steps_append]] at helps
  refine no_help subject (strange := Added) extra_looks ?_ ?_ (fun step member there => extra_apart step member ?_) helps
  · intro step member
    refine rules_plain ?_
    change _ ∈ steps differences ++ steps Subtracting.withoutBorrowing at member
    rw [← steps_append, mem_steps] at member
    simp only [inSteps, List.mem_append] at member ⊢; simp [member]
  · intro pair member
    simp only [questions, asked, each, List.mem_map] at member
    obtain ⟨_, ⟨problem, _, rfl⟩, rfl⟩ := member
    exact page_clean problem
  · change _ ∈ steps Subtracting.withoutBorrowing at there
    rw [mem_steps] at there; simp [inSteps, there]

/-- Digit sums don't help with digit differences, because the differences are recalled and not worked out from the sums. -/
theorem sums_no_help : ¬ EdgeHelps draft questions .digitSums .digitDifferences := by
  rintro ⟨_, helps⟩
  rw [show knownWithout draft .digitSums .digitDifferences = [] ++ steps [] by simp [knownWithout, draft, Skill.before]; rfl] at helps
  have inside : ∀ step ∈ [] ++ sums, step ∈ extra := fun step member => by simp only [List.nil_append] at member; simp [extra, member]
  refine no_help subject (strange := Added) (fun step member => extra_looks step (inside step member)) ?_ ?_ (fun step member there => extra_apart step (inside step member) ?_) helps
  · intro step member
    change _ ∈ [] ++ steps differences at member
    rw [List.nil_append, mem_steps] at member
    exact rules_plain (by simp [inSteps, member])
  · intro pair member item there
    simp only [questions, asked, facts, List.mem_map, List.mem_flatMap] at member
    obtain ⟨_, ⟨_, _, _, _, rfl⟩, rfl⟩ := member
    simp only [subject, SubtractingEffort.subject, List.mem_cons, List.not_mem_nil, or_false] at there
    rcases there with rfl | rfl <;> exact id
  · change _ ∈ steps differences at there
    rw [mem_steps] at there; simp [inSteps, there]

/-- Digit sums that only look at the two digits, as in `ColumnAddition.lean`. -/
def loose : List (Step Mark) := (List.range 10).flatMap fun first => (List.range 10).map fun second =>
  see [((0, 0), some (digit first)), ((0, 1), some (digit second))] (0, 2) (sum (first + second))

/-- With those, a learner who sees 8 − 3 can write 11 under it. -/
theorem loose_adds : ∃ move ∈ choices (steps (loose ++ inSteps)) (SubtractingEffort.subject.start (.subtract ⟨(8, 3), by decide⟩)),
    move.act = ⟨[], .written (-1, 2) (sum 11)⟩ := by decide +kernel

#print axioms edge_differences
#print axioms edge_without
#print axioms edge_borrowing
#print axioms loose_adds
#print axioms addition_no_help
#print axioms sums_no_help

end Ink.ColumnsDraft
