import SubtractingEffort
import WritingSumsEffort
import Carrying

/-! Seven edges help in the full draft DAG: the three to column subtraction and the four to multiplying by one digit.

Whether an edge helps depends only on what the learner knows before the later skill, and that is what the skills before it teach. So it is
enough to write down those skills. `draft` has column subtraction, multiplying by one digit and all ten skills that come before either of
them in `DAG.md`, with the same prerequisites. The rest of the draft can't change the result, unless a new skill comes before one of these.

`SubtractingEffort.lean` and `WritingSumsEffort.lean` prove the same edges for a learner who can't add. Here the learner also knows the digit
places, the digit sums and column addition. The edges still help because each of those rules looks for a mark that only comes with a question
about places or addition. For the digit sums that takes a note over each column that its digits are to be added. Without it, a learner who sees
8 over 3 in a subtraction can start to add them (`loose_adds`).

For the same reason, four other edges between these skills don't help with these rules. That says nothing about other ways to teach the same skills.
For example, a learner who finds 56 + 7 from 6 + 7 needs the digit sums.

The digit places and the digit sums can be mastered on the questions given here. For column addition that was only checked by running all 38 questions,
and it isn't proved. The seven edges don't depend on it.

A learner who always gets the additions practiced here right still does after learning to subtract and to multiply (`additions_still`).

A borrowed ten and a carried ten are different marks. If they looked the same, the learner would have to tell them apart in some other way.

Checking this takes many minutes with the files that it imports. `build.sh` leaves it out. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Ink.ColumnsDraft

open Columns Columns.Mark Mastery

/-! The skills that come before, apart from the ones for subtraction and multiplication. -/

/-- Point to the digit in the named place, up to the millions, by writing it below. A place to the left of the number has a 0. -/
def places : List (Step Mark) := (List.range 7).flatMap fun place : Nat =>
  see [((0, 0), some (asked place)), ((-1 - (place : Int), 0), none)] (0, 1) (digit 0) ::
    (List.range 10).map fun value => see [((0, 0), some (asked place)), ((-1 - (place : Int), 0), some (digit value))] (0, 1) (digit value)

/-- In a column with a note that it is to be added, 7 over 8 gives 15, and so on for every two digits. -/
def sums : List (Step Mark) := (List.range 10).flatMap fun first => (List.range 10).map fun second =>
  see [((0, 0), some (digit first)), ((0, 1), some (digit second)), ((0, -2), some adding)] (0, 2) (both (first + second))

/-- The learner sees the plus sign and notes over each column that it is to be added. Then they work from the right, as in `ColumnAddition.lean`.
The last carried 1 is written in front only if the column before it was added. A multiplication can end with a carried 1 too. -/
def columns : List (Step Mark) :=
  [see [((0, 0), some plus)] (-1, -2) adding, see [((0, 0), some plus)] (-1, -1) (carry 0),
    see [((0, -1), some (carry 1)), ((0, 0), none), ((1, -2), some adding)] (0, 3) (digit 1)] ++
  (List.range 10).map (fun value => see [((0, 0), some adding), ((-1, 2), some (digit value))] (-1, 0) adding) ++
  (List.range 19).flatMap fun value => (List.range 2).flatMap fun carried =>
    [see [((0, 2), some (both value)), ((0, -1), some (carry carried))] (0, 3) (digit ((value + carried) % 10)),
      see [((0, 2), some (both value)), ((0, -1), some (carry carried))] (-1, -1) (carry ((value + carried) / 10))]

/-- What the learner knows in addition. -/
def extra : List (Step Mark) := places ++ sums ++ columns

/-- A mark that only comes with a question about places or addition. A carry isn't one, because it comes with multiplications too. -/
def Added : Mark → Prop
  | plus | adding | both _ | asked _ => True
  | _ => False

instance : DecidablePred Added := fun mark => by cases mark <;> simp only [Added] <;> infer_instance

theorem looks_added {sees : List (Site × Option Mark)} {target place : Site} {writes mark : Mark} (added : Added mark) (inside : (place, some mark) ∈ sees) :
    Looks Added (see sees target writes) := by
  have there : (some place, some (Sign.mark mark)) ∈ (see sees target writes).sees.map fun look => (look.1.far, look.2) := by
    rw [show (see sees target writes).sees = near (sees.map fun look => (look.1, look.2.map .mark)) from rfl, near_far, List.map_map]
    exact List.mem_map.mpr ⟨_, inside, rfl⟩
  obtain ⟨look, seen, same⟩ := List.mem_map.mp there
  exact ⟨look, seen, mark, congrArg Prod.snd same, added⟩

/-- Every rule for places or addition looks for such a mark. -/
theorem extra_looks : ∀ step ∈ extra, Looks Added step := by
  intro step member
  simp only [extra, places, sums, columns, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (⟨place, _, rfl | ⟨_, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩) | ((rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl | rfl⟩
  · exact looks_added (mark := asked place) trivial (List.mem_cons_self ..)
  · exact looks_added (mark := asked place) trivial (List.mem_cons_self ..)
  · exact looks_added (place := (0, -2)) (mark := adding) trivial (by simp)
  · exact looks_added (mark := plus) trivial (List.mem_cons_self ..)
  · exact looks_added (mark := plus) trivial (List.mem_cons_self ..)
  · exact looks_added (place := (1, -2)) (mark := adding) trivial (by simp)
  · exact looks_added (mark := adding) trivial (List.mem_cons_self ..)
  all_goals exact looks_added (mark := both _) trivial (List.mem_cons_self ..)

/-- The rule neither writes nor looks for such a mark. -/
def Other (step : Step Mark) : Prop := (match step.does with | .write _ (.mark mark) => ¬ Added mark | _ => False) ∧
  ∀ look ∈ step.sees, match look.2 with | some (.mark mark) => ¬ Added mark | _ => True

instance (step : Step Mark) : Decidable (Other step) := by
  unfold Other
  refine @instDecidableAnd _ _ (by split <;> infer_instance) (@List.decidableBAll _ _ (fun look => by split <;> infer_instance) _)

theorem Other.plain {step : Step Mark} (other : Other step) : Plain Added step := by
  rintro mark (⟨place, does⟩ | does) <;> have := other.1 <;> rw [does] at this
  · exact this
  · exact this.elim

theorem Other.apart {step : Step Mark} (other : Other step) : step ∉ extra := fun member => by
  obtain ⟨look, seen, mark, same, added⟩ := extra_looks step member
  have := other.2 look seen
  rw [same] at this; exact this added

/-- That holds for every rule for subtraction and for multiplication. -/
theorem subtraction_other : ∀ step ∈ Subtracting.inSteps, Other step := by decide +kernel
theorem multiplication_other : ∀ step ∈ Multiplying.inSteps, Other step := by decide +kernel

/-- A column subtraction shows only digits and a minus sign. -/
theorem subtraction_clean (problem : Subtracting.Problem) : ∀ item ∈ Subtracting.page problem, ¬ Added item.2 := by
  intro item member
  simp only [Subtracting.page, Subtracting.givenSites, List.mem_filterMap, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false, Option.map_eq_some_iff] at member
  obtain ⟨place, rfl | ⟨column, few, rfl | rfl⟩, mark, here, rfl⟩ := member
  · cases (show some minus = some mark from here); exact id
  · cases (Subtracting.top_cell few).symm.trans here; exact id
  · cases (Subtracting.bottom_cell few).symm.trans here; exact id

/-- A multiplication shows only digits, a cross and a line. -/
theorem multiplication_clean (problem : Multiplying.Problem) : ∀ item ∈ Multiplying.page problem, ¬ Added item.2 := by
  intro item member
  obtain ⟨place, _, here⟩ := List.mem_filterMap.mp member
  obtain ⟨mark, here, rfl⟩ := Option.map_eq_some_iff.mp here
  simp only [Multiplying.finished] at here
  repeat' split at here
  all_goals first | (cases here; exact id) | cases here

/-! The questions. -/

inductive Asked where
  /-- A subtraction, as in `SubtractingEffort.lean`. -/
  | subtraction (question : SubtractingEffort.Question)
  /-- A multiplication by one digit, as in `MultiplyingEffort.lean`. -/
  | multiplication (question : MultiplyingEffort.Question)
  /-- The digit in a place of a number. The digits are given units first. -/
  | place (digits : List Nat) (place : Nat)
  | digits (first second : Nat)
  /-- An addition, column by column from the right. -/
  | add (columns : List (Nat × Nat))

def number (digits : List Nat) : Nat := digits.foldr (fun digit rest => digit + 10 * rest) 0

def subject : Subject Mark Asked where
  page
    | .subtraction question => SubtractingEffort.subject.page question
    | .multiplication question => MultiplyingEffort.subject.page question
    | .place digits place => ((0, 0), asked place) :: digits.mapIdx fun column value => ((-1 - (column : Int), 0), digit value)
    | .digits first second => [((0, 0), digit first), ((0, 1), digit second), ((0, -2), adding)]
    | .add columns => ((0, 0), plus) :: (columns.mapIdx fun column (first, second) => [(Subtracting.site column 0, digit first), (Subtracting.site column 1, digit second)]).flatten
  right
    | .subtraction question, page => SubtractingEffort.subject.right question page
    | .multiplication question, page => MultiplyingEffort.subject.right question page
    | .place digits place, page => page.at (0, 1) = some (digit (digits.getD place 0))
    | .digits first second, page => page.at (0, 2) = some (both (first + second))
    | .add columns, page =>
      let answer := number (columns.map (·.1)) + number (columns.map (·.2))
      (List.range (columns.length + 1)).all fun column => page.at (Subtracting.site column 3) =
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
  | .digits first second => ((0, 2), both (first + second)) :: subject.page (.digits first second)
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
  | timesTables
  | addingCarry
  | withoutCarrying
  | writingSums
  | byOneDigit
deriving DecidableEq

/-- What comes before each skill in `DAG.md`, with everything that comes before that. -/
def Skill.before : Skill → List Skill
  | .digitPlaces | .digitSums | .writingSums => []
  | .columnAddition => [.digitPlaces, .digitSums]
  | .digitDifferences | .addingCarry => [.digitSums]
  | .withoutBorrowing => [.digitPlaces, .digitSums, .columnAddition, .digitDifferences]
  | .borrowing => [.digitPlaces, .digitSums, .columnAddition, .digitDifferences, .withoutBorrowing]
  | .columnSubtraction => [.digitPlaces, .digitSums, .columnAddition, .digitDifferences, .withoutBorrowing, .borrowing]
  | .timesTables => [.digitPlaces, .digitSums, .columnAddition]
  | .withoutCarrying => [.digitPlaces, .digitSums, .columnAddition, .timesTables]
  | .byOneDigit => [.digitPlaces, .digitSums, .columnAddition, .timesTables, .addingCarry, .withoutCarrying, .writingSums]

inductive Task where
  | subtract
  | multiply

def tasks : Task → Asked → Prop
  | .subtract, question => ∃ problem, question = .subtraction (.subtract problem)
  | .multiply, question => ∃ problem, question = .multiplication (.multiply problem)

/-- The order of the list doesn't matter. The skills for addition are listed last to fit `helps_carries`.
The tasks play no part in whether an edge helps. -/
def draft : Course (learner subject tasks) Skill where
  dag := {
    vertices := [.digitDifferences, .withoutBorrowing, .borrowing, .columnSubtraction, .timesTables, .addingCarry, .withoutCarrying, .writingSums, .byOneDigit,
      .digitPlaces, .digitSums, .columnAddition]
    nodup := by decide
    before := fun one other => one ∈ other.before
    ends := by intro one other _; cases one <;> cases other <;> simp
    irrefl := by intro one; cases one <;> simp [Skill.before]
    trans := by intro one other third; cases one <;> cases other <;> cases third <;> simp [Skill.before] }
  part := fun
    | .digitPlaces => steps places
    | .digitSums => steps sums
    | .columnAddition => steps columns
    | .digitDifferences => steps Subtracting.differences
    | .withoutBorrowing => steps Subtracting.withoutBorrowing
    | .borrowing => steps Subtracting.borrowing
    | .columnSubtraction => steps Subtracting.borrowingFromZero
    | .timesTables => steps Multiplying.timesTables
    | .addingCarry => steps Multiplying.addingTheCarry
    | .withoutCarrying => steps Multiplying.withoutCarrying
    | .writingSums => steps MultiplyingEffort.writingSums
    | .byOneDigit => steps Multiplying.lastCarries
  anchor
    | .subtract => .columnSubtraction
    | .multiply => .byOneDigit
  taught := by rintro (_ | _) <;> simp
  writing := ()

instance (first second : Skill) : Decidable (draft.dag.before first second) := inferInstanceAs (Decidable (first ∈ second.before))

/-- For subtraction and multiplication, the same questions as in `SubtractingEffort.lean`, `MultiplyingEffort.lean` and `WritingSumsEffort.lean`. -/
def minus_ (weights : Weights SubtractingEffort.Question) : Weights Asked := weights.map fun pair => (.subtraction pair.1, pair.2)
def times_ (weights : Weights MultiplyingEffort.Question) : Weights Asked := weights.map fun pair => (.multiplication pair.1, pair.2)

def questions : Skill → Weights Asked
  | .digitPlaces => placeQuestions
  | .digitSums => sumQuestions
  | .columnAddition => addQuestions
  | .digitDifferences => minus_ SubtractingEffort.facts
  | .withoutBorrowing => minus_ (SubtractingEffort.each SubtractingEffort.easy)
  | .borrowing => minus_ (SubtractingEffort.each SubtractingEffort.borrows)
  | .columnSubtraction => minus_ (SubtractingEffort.each SubtractingEffort.problems)
  | .timesTables => times_ MultiplyingEffort.tableQuestions
  | .addingCarry => times_ MultiplyingEffort.carryQuestions
  | .withoutCarrying => times_ (MultiplyingEffort.each MultiplyingEffort.easy)
  | .writingSums => times_ MultiplyingEffort.writeQuestions
  | .byOneDigit => times_ (MultiplyingEffort.each MultiplyingEffort.problems)

theorem subtractions_clean {some_ : List Subtracting.Problem} : ∀ pair ∈ SubtractingEffort.each some_, ∀ item ∈ SubtractingEffort.subject.page pair.1, ¬ Added item.2 := by
  intro pair member; obtain ⟨problem, _, rfl⟩ := List.mem_map.mp member; exact subtraction_clean problem

theorem multiplications_clean {some_ : List Multiplying.Problem} : ∀ pair ∈ MultiplyingEffort.each some_, ∀ item ∈ MultiplyingEffort.subject.page pair.1, ¬ Added item.2 := by
  intro pair member; obtain ⟨problem, _, rfl⟩ := List.mem_map.mp member; exact multiplication_clean problem

/-- What helps a learner who can't add with subtraction, also helps one who can. -/
theorem subtraction_still {known first second : List (Step Mark)} {some_ : List Subtracting.Problem} (rules : ∀ step ∈ known ++ first ++ second, step ∈ Subtracting.inSteps)
    (small : Helps SubtractingEffort.subject (steps known) (steps first) (steps second) (SubtractingEffort.each some_)) :
    Helps subject (steps known ++ steps extra) (steps first) (steps second) (minus_ (SubtractingEffort.each some_)) :=
  (helps_among SubtractingEffort.subject subject .subtraction (fun _ => rfl) fun _ => rfl).mpr ((helps_carries _ extra_looks
    (fun step member => (subtraction_other step (rules step (by simpa only [← steps_append, mem_steps] using member))).plain) subtractions_clean
    fun step there member => (subtraction_other step (rules step (List.mem_append_right _ (mem_steps.mp member)))).apart there).mpr small)

/-- The same holds for multiplication. -/
theorem multiplication_still {known first second : List (Step Mark)} {some_ : List Multiplying.Problem} (rules : ∀ step ∈ known ++ first ++ second, step ∈ Multiplying.inSteps)
    (small : Helps MultiplyingEffort.subject (steps known) (steps first) (steps second) (MultiplyingEffort.each some_)) :
    Helps subject (steps known ++ steps extra) (steps first) (steps second) (times_ (MultiplyingEffort.each some_)) :=
  (helps_among MultiplyingEffort.subject subject .multiplication (fun _ => rfl) fun _ => rfl).mpr ((helps_carries _ extra_looks
    (fun step member => (multiplication_other step (rules step (by simpa only [← steps_append, mem_steps] using member))).plain) multiplications_clean
    fun step there member => (multiplication_other step (rules step (List.mem_append_right _ (mem_steps.mp member)))).apart there).mpr small)

/-! Additions stay the same after learning to subtract and to multiply. -/

/-- A mark that only comes with a subtraction or a multiplication. -/
def Foreign : Mark → Prop
  | digit _ | plus | carry _ | adding | both _ | asked _ => False
  | _ => True

instance : DecidablePred Foreign := fun mark => by cases mark <;> simp only [Foreign] <;> infer_instance

/-- Every rule for subtraction and for multiplication looks for such a mark. -/
theorem later_looks : ∀ step ∈ Subtracting.inSteps ++ Multiplying.inSteps, Looks Foreign step := by
  have checked : ∀ step ∈ Subtracting.inSteps ++ Multiplying.inSteps, ∃ look ∈ step.sees, (match look.2 with | some (.mark mark) => decide (Foreign mark) | _ => false) = true := by
    decide +kernel
  intro step member
  obtain ⟨look, seen, foreign⟩ := checked step member
  split at foreign
  · rename_i mark same; exact ⟨look, seen, mark, same, of_decide_eq_true foreign⟩
  · cases foreign

/-- So a learner who always gets these additions right still does after learning to subtract and to multiply, and one
who doesn't, still doesn't. -/
theorem additions_still (count : Nat) : Answers subject (steps extra ++ steps (Subtracting.inSteps ++ Multiplying.inSteps)) count addQuestions ↔
    Answers subject (steps extra) count addQuestions := by
  have plain : ∀ step ∈ extra, Plain Foreign step := by
    have checked : ∀ step ∈ extra, (match step.does with | .write _ (.mark mark) => decide (¬ Foreign mark) | _ => false) = true := by decide +kernel
    intro step member mark writes
    have := checked step member
    rcases writes with ⟨_, does⟩ | does <;> rw [does] at this
    · exact of_decide_eq_true this
    · cases this
  have := answers_more subject (before := steps extra) (between := []) (after := []) later_looks (fun step member => plain step (by
    simpa only [List.append_nil, mem_steps] using member)) (by decide +kernel : ∀ pair ∈ addQuestions, ∀ item ∈ subject.page pair.1, ¬ Foreign item.2) count
  simpa only [List.append_nil] using this

/-! The edges. -/

/-- The digit differences help with subtracting without borrowing. -/
theorem edge_differences : EdgeHelps draft questions .digitDifferences .withoutBorrowing := by
  refine ⟨⟨by decide, by rintro ⟨middle, one, two⟩; cases middle <;> revert one two <;> decide⟩, ?_⟩
  have := subtraction_still (known := []) (fun step member => by simp only [List.nil_append, List.mem_append, Subtracting.inSteps] at member ⊢; grind) SubtractingEffort.differences_help
  rwa [show knownWithout draft .digitDifferences .withoutBorrowing = steps [] ++ steps extra by
    simp [knownWithout, draft, Skill.before, extra, steps_append]; rfl]

/-- Subtracting without borrowing helps with borrowing. -/
theorem edge_withoutBorrowing : EdgeHelps draft questions .withoutBorrowing .borrowing := by
  refine ⟨⟨by decide, by rintro ⟨middle, one, two⟩; cases middle <;> revert one two <;> decide⟩, ?_⟩
  have := subtraction_still (fun step member => by simp only [List.mem_append, Subtracting.inSteps] at member ⊢; grind) SubtractingEffort.without_helps
  rwa [show knownWithout draft .withoutBorrowing .borrowing = steps Subtracting.differences ++ steps extra by
    simp [knownWithout, draft, Skill.before, extra, steps_append]]

/-- Borrowing helps with column subtraction. -/
theorem edge_borrowing : EdgeHelps draft questions .borrowing .columnSubtraction := by
  refine ⟨⟨by decide, by rintro ⟨middle, one, two⟩; cases middle <;> revert one two <;> decide⟩, ?_⟩
  have := subtraction_still (fun step member => by simp only [List.mem_append, Subtracting.inSteps] at member ⊢; grind) SubtractingEffort.borrowing_helps
  rwa [show knownWithout draft .borrowing .columnSubtraction = steps (Subtracting.differences ++ Subtracting.withoutBorrowing) ++ steps extra by
    simp [knownWithout, draft, Skill.before, extra, steps_append]]

/-- The times tables help with multiplying without carrying. -/
theorem edge_tables : EdgeHelps draft questions .timesTables .withoutCarrying := by
  refine ⟨⟨by decide, by rintro ⟨middle, one, two⟩; cases middle <;> revert one two <;> decide⟩, ?_⟩
  have := multiplication_still (known := []) (fun step member => by simp only [List.nil_append, List.mem_append, Multiplying.inSteps] at member ⊢; grind) MultiplyingEffort.tables_help
  rwa [show knownWithout draft .timesTables .withoutCarrying = steps [] ++ steps extra by
    simp [knownWithout, draft, Skill.before, extra, steps_append]; rfl]

/-- Adding a carry helps with multiplying by one digit. -/
theorem edge_carry : EdgeHelps draft questions .addingCarry .byOneDigit := by
  refine ⟨⟨by decide, by rintro ⟨middle, one, two⟩; cases middle <;> revert one two <;> decide⟩, ?_⟩
  have := multiplication_still (fun step member => by simp only [List.mem_append, MultiplyingEffort.writingSums, Multiplying.withCarrying, Multiplying.inSteps] at member ⊢; grind) MultiplyingEffort.adding_helps
  rwa [show knownWithout draft .addingCarry .byOneDigit = steps (Multiplying.timesTables ++ Multiplying.withoutCarrying ++ MultiplyingEffort.writingSums) ++ steps extra by
    simp [knownWithout, draft, Skill.before, extra, steps_append]]

/-- Multiplying without carrying helps with multiplying by one digit. -/
theorem edge_withoutCarrying : EdgeHelps draft questions .withoutCarrying .byOneDigit := by
  refine ⟨⟨by decide, by rintro ⟨middle, one, two⟩; cases middle <;> revert one two <;> decide⟩, ?_⟩
  have := multiplication_still (fun step member => by simp only [List.mem_append, MultiplyingEffort.writingSums, Multiplying.withCarrying, Multiplying.inSteps] at member ⊢; grind) MultiplyingEffort.easy_helps
  rwa [show knownWithout draft .withoutCarrying .byOneDigit = steps (Multiplying.timesTables ++ Multiplying.addingTheCarry ++ MultiplyingEffort.writingSums) ++ steps extra by
    simp [knownWithout, draft, Skill.before, extra, steps_append]]

/-- Writing down the sum of a column helps with multiplying by one digit. -/
theorem edge_writing : EdgeHelps draft questions .writingSums .byOneDigit := by
  refine ⟨⟨by decide, by rintro ⟨middle, one, two⟩; cases middle <;> revert one two <;> decide⟩, ?_⟩
  have := multiplication_still (fun step member => by simp only [List.mem_append, MultiplyingEffort.writingSums, Multiplying.withCarrying, Multiplying.inSteps] at member ⊢; grind) MultiplyingEffort.writing_helps
  rwa [show knownWithout draft .writingSums .byOneDigit = steps (Multiplying.timesTables ++ Multiplying.addingTheCarry ++ Multiplying.withoutCarrying) ++ steps extra by
    simp [knownWithout, draft, Skill.before, extra, steps_append]]

/-! With these rules, four other edges between the skills of `draft` don't help, because no rule for addition is ever used in a subtraction or a
multiplication. -/

/-- Rules for addition don't help with questions that show no mark for it. -/
theorem addition_unused {known second first other : List (Step Mark)} {weights : Weights Asked} (inside : ∀ step ∈ other ++ first, step ∈ extra)
    (rules : ∀ step ∈ known ++ second, Other step) (clean : ∀ pair ∈ weights, ∀ item ∈ subject.page pair.1, ¬ Added item.2) :
    ¬ Helps subject (steps known ++ steps other) (steps first) (steps second) weights :=
  no_help subject (fun step member => extra_looks step (inside step member)) (fun step member => (rules step (by rwa [← steps_append, mem_steps] at member)).plain) clean
    fun step member there => (rules step (List.mem_append_right _ (mem_steps.mp there))).apart (inside step member)

/-- Column addition doesn't help with subtracting without borrowing. That it is familiar to work in columns from the right doesn't count,
because no rule says so by itself. -/
theorem addition_no_help : ¬ EdgeHelps draft questions .columnAddition .withoutBorrowing := by
  rintro ⟨_, helps⟩
  rw [show knownWithout draft .columnAddition .withoutBorrowing = steps Subtracting.differences ++ steps (places ++ sums) by
    simp [knownWithout, draft, Skill.before, steps_append]] at helps
  refine addition_unused (fun _ => id) (fun step member => subtraction_other step ?_) (List.forall_mem_map.mpr subtractions_clean) helps
  simp only [List.mem_append, Subtracting.inSteps] at member ⊢; grind

/-- Digit sums don't help with digit differences, because the differences are recalled and not worked out from the sums. -/
theorem sums_no_help : ¬ EdgeHelps draft questions .digitSums .digitDifferences := by
  rintro ⟨_, helps⟩
  rw [show knownWithout draft .digitSums .digitDifferences = steps [] ++ steps [] by simp [knownWithout, draft, Skill.before]; rfl] at helps
  refine addition_unused (fun step member => ?_) (fun step member => subtraction_other step ?_) (by decide +kernel) helps
  · simp only [List.nil_append] at member; simp [extra, member]
  · simp only [List.nil_append] at member; simp [Subtracting.inSteps, member]

/-- Column addition doesn't help with the times tables, because the products are recalled and not worked out from others. -/
theorem addition_no_help_tables : ¬ EdgeHelps draft questions .columnAddition .timesTables := by
  rintro ⟨_, helps⟩
  rw [show knownWithout draft .columnAddition .timesTables = steps [] ++ steps (places ++ sums) by simp [knownWithout, draft, Skill.before, steps_append]; rfl] at helps
  refine addition_unused (fun _ => id) (fun step member => multiplication_other step ?_) (by decide +kernel) helps
  simp only [List.nil_append] at member; simp [Multiplying.inSteps, member]

/-- Digit sums don't help with adding a carry, because 56 + 7 is recalled as one fact and not worked out from 6 + 7. -/
theorem sums_no_help_carry : ¬ EdgeHelps draft questions .digitSums .addingCarry := by
  rintro ⟨_, helps⟩
  rw [show knownWithout draft .digitSums .addingCarry = steps [] ++ steps [] by simp [knownWithout, draft, Skill.before]; rfl] at helps
  refine addition_unused (fun step member => ?_) (fun step member => multiplication_other step ?_) (by decide +kernel) helps
  · simp only [List.nil_append] at member; simp [extra, member]
  · simp only [List.nil_append] at member; simp [Multiplying.inSteps, member]

/-- Digit sums that only look at the two digits, as in `ColumnAddition.lean`. -/
def loose : List (Step Mark) := (List.range 10).flatMap fun first => (List.range 10).map fun second =>
  see [((0, 0), some (digit first)), ((0, 1), some (digit second))] (0, 2) (both (first + second))

/-- With those, a learner who sees 8 − 3 can write 11 under it. -/
theorem loose_adds : ∃ move ∈ choices (steps (loose ++ Subtracting.inSteps)) (SubtractingEffort.subject.start (.subtract ⟨(8, 3), by decide⟩)),
    move.act = ⟨[], .written (-1, 2) (both 11)⟩ := by decide +kernel

#print axioms edge_differences
#print axioms edge_withoutBorrowing
#print axioms edge_borrowing
#print axioms edge_tables
#print axioms edge_carry
#print axioms edge_withoutCarrying
#print axioms edge_writing
#print axioms addition_no_help
#print axioms sums_no_help
#print axioms addition_no_help_tables
#print axioms sums_no_help_carry
#print axioms loose_adds
#print axioms additions_still

end Ink.ColumnsDraft
