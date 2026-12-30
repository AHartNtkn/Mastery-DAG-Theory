import Subtracting
import Settling

/-! Taking a number away again and again, as in a long division. Each subtraction is below the one before, and what is left is copied to its top row.

This tries out how much has to be proved when a skill is used inside a longer calculation. The rules for subtracting aren't gone through again: that
each one is right here follows from `Subtracting.lean`, because none of them looks beyond its own subtraction. What is new is the one kind of rule that
copies, and what the whole page looks like. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Repeating

open Decimal Columns Columns.Mark

/-- Take `amount` away from `start` so many `times`. -/
structure Problem where
  start : Nat
  amount : Nat
  times : Nat
  size : Nat
  less : times * amount ≤ start
  fits : width start ≤ size

/-- The subtraction that comes after `turn` others. -/
def part (problem : Problem) (turn : Fin problem.times) : Subtracting.Problem where
  first := problem.start - turn * problem.amount
  second := problem.amount
  places := problem.size
  less := by
    have := Nat.mul_le_mul_right problem.amount (show turn.val + 1 ≤ problem.times from turn.isLt)
    have := problem.less
    rw [Nat.add_mul] at *; omega
  fits := width_le (Nat.lt_of_lt_of_le (width_pos _) problem.fits)
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) problem.fits)))

/-- Each subtraction takes up seven rows. -/
def corner (problem : Problem) (turn : Fin problem.times) : Site := (0, 7 * (turn.val : Int))

def finished (problem : Problem) (place : Site) : Option Mark :=
  if inside : -3 ≤ place.2 ∧ ((place.2 + 3) / 7).toNat < problem.times then
    Subtracting.finished (part problem ⟨((place.2 + 3) / 7).toNat, inside.2⟩) (place.1, (place.2 + 3) % 7 - 3)
  else none

theorem finished_part (problem : Problem) (turn : Fin problem.times) (x y : Int) (low : -3 ≤ y) (high : y ≤ 3) :
    finished problem (x, 7 * (turn.val : Int) + y) = Subtracting.finished (part problem turn) (x, y) := by
  have one : ((7 * (turn.val : Int) + y + 3) / 7).toNat = turn.val := by omega
  have two : (7 * (turn.val : Int) + y + 3) % 7 - 3 = y := by omega
  simp only [finished, one, two]
  rw [dite_eq_left_of_eq_true (by simp; omega)]

/-- The row that a mark is always in, if it is only used for subtracting. -/
def home : Mark → Option Int
  | minus => some 0
  | lent _ => some (-1)
  | left _ | nine => some (-2)
  | now _ => some (-3)
  | _ => none

theorem subtracting_keeps {sees : List (Site × Option Mark)} {target : Site} {mark : Mark} (member : see sees target mark ∈ Subtracting.inSteps) : Keeps home (-3) 3 sees target := by
  have : ∀ step ∈ Subtracting.inSteps, keeps home (-3) 3 step := by decide +kernel
  exact keeps_of (this _ member)

theorem home_row {problem : Subtracting.Problem} {x y : Int} {mark : Mark} {row : Int} (here : Subtracting.finished problem (x, y) = some mark)
    (at_ : home mark = some row) : y = row := by
  cases mark <;> simp only [home, Option.some.injEq, reduceCtorEq] at at_ <;> subst at_
  · exact (Subtracting.of_minus here).2
  · obtain ⟨_, _, row, _⟩ := Subtracting.of_lent here; exact row
  · obtain ⟨_, _, row, _⟩ := Subtracting.of_left here; exact row
  · obtain ⟨_, _, row, _⟩ := Subtracting.of_nine here; exact row
  · obtain ⟨_, _, row, _⟩ := Subtracting.of_now here; exact row

theorem holds (problem : Problem) : Holds home (-3) 3 (finished problem) (corner problem) fun turn => Subtracting.finished (part problem turn) where
  alike turn x y low high := by simp only [shift, corner, Int.zero_add]; exact finished_part problem turn x y low high
  inside x y mark row here at_ := by
    unfold finished at here; split at here
    · rename_i inside
      have := home_row here at_
      exact ⟨⟨_, inside.2⟩, by simp only [corner] at *; omega⟩
    · cases here
  rows turn x y mark row := home_row

/-- What is left goes to the top of the next subtraction, if there is one. -/
def copy (from_ value below : Nat) : Step Mark :=
  see [((0, 0), some (now from_)), ((0, 6), some (digit value)), ((0, 11), some (digit below))] (0, 10) (digit value)

def copying : List (Step Mark) := (List.range 20).flatMap fun from_ => (List.range 10).flatMap fun value => (List.range 10).map (copy from_ value)

theorem subtracting_sure {sees : List (Site × Option Mark)} {target : Site} {mark : Mark} (member : see sees target mark ∈ Subtracting.inSteps) (problem : Problem) :
    Sure (finished problem) sees target mark :=
  (holds problem).sure (subtracting_keeps member) fun _ _ seen => (Subtracting.fit (Subtracting.inSteps_rule _ member) seen).1

theorem turn_of {problem : Problem} {x y : Int} {mark : Mark} (here : finished problem (x, y) = some mark) :
    ∃ (turn : Fin problem.times) (row : Int), y = 7 * (turn.val : Int) + row ∧ -3 ≤ row ∧ row ≤ 3 ∧ Subtracting.finished (part problem turn) (x, row) = some mark := by
  unfold finished at here; split at here
  · rename_i inside
    exact ⟨⟨_, inside.2⟩, (y + 3) % 7 - 3, by simp only at *; omega, by omega, by omega, here⟩
  · cases here

theorem copying_sure (from_ value below : Nat) (problem : Problem) :
    Sure (finished problem) [((0, 0), some (now from_)), ((0, 6), some (digit value)), ((0, 11), some (digit below))] (0, 10) (digit value) := by
  rintro ⟨x, y⟩ seen
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift, Int.add_zero] at seen ⊢
  obtain ⟨one, two, three⟩ := seen
  obtain ⟨turn, row, rfl, _, _, here⟩ := turn_of one
  obtain ⟨column, rfl, rfl, few, _⟩ := Subtracting.of_now here
  obtain ⟨next, row, same, _, _, _⟩ := turn_of three
  obtain ⟨rfl, after⟩ : row = 1 ∧ next.val = turn.val + 1 := by omega
  rw [show 7 * (turn.val : Int) + -3 + 6 = 7 * (turn.val : Int) + 3 by omega, finished_part _ _ _ _ (by omega) (by omega)] at two
  have answer := (Subtracting.answer_right (part problem turn) few).symm.trans two
  rw [show 7 * (turn.val : Int) + -3 + 10 = 7 * (next.val : Int) + 0 by omega, finished_part _ _ _ _ (by omega) (by omega)]
  refine (Subtracting.top_cell (problem := part problem next) few).trans (Eq.trans ?_ answer)
  simp only [Subtracting.top, part, after, Nat.add_mul, Nat.one_mul, Nat.sub_sub]

/-! What the question shows. -/

def Given (problem : Problem) (place : Site) : Prop := ∃ turn < problem.times, place = (0, 7 * (turn : Int)) ∨
  ∃ column < problem.size, place = (-1 - (column : Int), 7 * (turn : Int) + 1) ∨ (turn = 0 ∧ place = (-1 - (column : Int), 0))

def givenSites (problem : Problem) : List Site := (List.range problem.times).flatMap fun turn : Nat => (0, 7 * (turn : Int)) ::
  (List.range problem.size).flatMap fun column : Nat => (-1 - (column : Int), 7 * (turn : Int) + 1) :: if turn = 0 then [(-1 - (column : Int), 0)] else []

theorem mem_given {problem : Problem} {place : Site} : place ∈ givenSites problem ↔ Given problem place := by
  simp only [givenSites, Given, List.mem_flatMap, List.mem_range, List.mem_cons]
  refine exists_congr fun turn => and_congr_right fun _ => or_congr_right (exists_congr fun column => and_congr_right fun _ => or_congr_right ?_)
  split <;> simp [*]

/-- The first number at the top, and in each subtraction the minus sign and the number to take away. -/
def page (problem : Problem) : Page Mark := (givenSites problem).filterMap fun place => (finished problem place).map fun mark => (place, mark)

open Classical in
theorem given_at (problem : Problem) (place : Site) : (page problem).at place = if Given problem place then finished problem place else none := by
  rw [page, Page.at_built]; simp only [mem_given]

/-- An order in which the places can be filled: one subtraction after the other, and in each of them the top row first. -/
def key (place : Site) : Nat × Nat :=
  (((place.2 + 3) / 7).toNat, if (place.2 + 3) % 7 = 3 then 0 else Subtracting.rank (place.1, (place.2 + 3) % 7 - 3) + 1)

def Before (one other : Site) : Prop := Prod.Lex (· < ·) (· < ·) (key one) (key other)

theorem key_part (turn : Nat) (x y : Int) (low : -3 ≤ y) (high : y ≤ 3) : key (x, 7 * (turn : Int) + y) = (turn, if y = 0 then 0 else Subtracting.rank (x, y) + 1) := by
  have one : ((7 * (turn : Int) + y + 3) / 7).toNat = turn := by omega
  have two : (7 * (turn : Int) + y + 3) % 7 - 3 = y := by omega
  have three : (7 * (turn : Int) + y + 3) % 7 = 3 ↔ y = 0 := by omega
  simp only [key, one, two, three]

theorem copy_inj {from_ value below : Nat} : copy from_ value below = see [((0, 0), some (now from_)), ((0, 6), some (digit value)), ((0, 11), some (digit below))] (0, 10) (digit value) := rfl

theorem given_or_blank {problem : Subtracting.Problem} {place : Site} (there : Subtracting.finished problem place ≠ none) :
    place ∈ Subtracting.givenSites problem ∨ place ∈ Subtracting.blanks problem := by
  by_cases given : place ∈ Subtracting.givenSites problem
  · exact .inl given
  · exact .inr (((Subtracting.all_fill problem).listed place).mpr ⟨by rw [Subtracting.page, Page.at_built, ite_eq_right given], there⟩)

theorem fills (problem : Problem) : Fills (Subtracting.inSteps ++ copying) (page problem) (finished problem) Before where
  order := InvImage.wf key ((Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  seeing step member := by
    rcases List.mem_append.mp member with member | member
    · exact Subtracting.seeing (Subtracting.inSteps_rule _ member)
    · simp only [copying, List.mem_flatMap, List.mem_map] at member
      obtain ⟨_, _, _, _, _, _, rfl⟩ := member; exact ⟨_, _, _, rfl, _, .head _⟩
  start place mark here := by rw [given_at] at here; split at here; exact here; cases here
  finite := by
    refine ⟨(List.finRange problem.times).flatMap fun turn => (Subtracting.givenSites (part problem turn) ++ Subtracting.blanks (part problem turn)).map
      (shift (corner problem turn)), ?_⟩
    rintro ⟨x, y⟩ there
    obtain ⟨mark, here⟩ := Option.ne_none_iff_exists'.mp there
    obtain ⟨turn, row, rfl, low, high, here⟩ := turn_of here
    refine List.mem_flatMap.mpr ⟨turn, List.mem_finRange _, List.mem_map.mpr ⟨(x, row), List.mem_append.mpr (given_or_blank (by simp [here])), ?_⟩⟩
    simp [shift, corner]
  belongs sees target mark member place seen blank _ := by
    have sure : Sure (finished problem) sees target mark ∧ ∀ look ∈ sees, look.2 ≠ none := by
      rcases List.mem_append.mp member with member | member
      · refine ⟨subtracting_sure member problem, fun look there none_ => ?_⟩
        obtain ⟨_, _, _, _, _, near, _⟩ := subtracting_keeps member
        exact (near _ there).1 none_
      · simp only [copying, List.mem_flatMap, List.mem_map] at member
        obtain ⟨from_, _, value, _, below, _, same⟩ := member
        obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp same
        exact ⟨copying_sure _ _ _ _, by simp⟩
    refine ⟨sure.1 place fun look there => ?_, fun far there => absurd rfl (sure.2 _ there)⟩
    obtain ⟨far, _ | mark⟩ := look
    · exact absurd rfl (sure.2 _ there)
    · exact seen _ _ there
  cue place there blank := by
    obtain ⟨x, y⟩ := place
    obtain ⟨mark, here⟩ := Option.ne_none_iff_exists'.mp there
    obtain ⟨turn, row, rfl, low, high, here⟩ := turn_of here
    rw [given_at] at blank
    have hidden : ¬ Given problem (x, 7 * (turn.val : Int) + row) := fun given => there (by simpa [given] using blank)
    rcases given_or_blank (problem := part problem turn) (place := (x, row)) (by simp [here]) with given | due
    · simp only [Subtracting.givenSites, List.mem_cons, List.mem_flatMap, List.mem_range, Prod.mk.injEq, Subtracting.site, List.not_mem_nil, or_false] at given
      rcases given with ⟨rfl, rfl⟩ | ⟨column, few, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact absurd ⟨turn, turn.isLt, .inl (by simp)⟩ hidden
      · match same : turn.val with
        | 0 => exact absurd ⟨0, by omega, .inr ⟨column, few, .inr ⟨rfl, by simp [same]⟩⟩⟩ hidden
        | last + 1 =>
          let before : Fin problem.times := ⟨last, by omega⟩
          have less : Subtracting.taken (part problem before) column < 20 := by
            have := digit_lt (part problem before).first column
            have := Subtracting.borrowed_le (part problem before) (column + 1)
            unfold Subtracting.taken Subtracting.top; omega
          have earlier : ∀ row : Int, -3 ≤ row → row ≤ 3 → Before (-1 - (column : Int), 7 * (last : Int) + row) (-1 - (column : Int), 7 * ((last + 1 : Nat) : Int)) := by
            intro row one two
            rw [Before, ← Int.add_zero (7 * ((last + 1 : Nat) : Int)), key_part _ _ _ one two, key_part _ _ 0 (by omega) (by omega)]; exact Prod.Lex.left _ _ (by omega)
          have at_ : ∀ row : Int, 7 * (last : Int) + -3 + row = 7 * (before.val : Int) + (row - 3) := by intro row; simp only [before]; omega
          have top := Subtracting.top_cell (problem := part problem turn) (column := column) few
          have bottom := Subtracting.bottom_cell (problem := part problem turn) (column := column) few
          refine ⟨_, _, _, (-1 - (column : Int), 7 * (last : Int) + -3), List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr less,
            List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (digit_lt (part problem turn).first column),
              List.mem_map.mpr ⟨_, List.mem_range.mpr (digit_lt (part problem turn).second column), rfl⟩⟩⟩), ?_, ?_⟩
          · simp only [shift, Prod.mk.injEq]; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift, Int.add_zero]
            have answer := Subtracting.answer_right (part problem before) (column := column) few
            have same_ : (part problem before).first - (part problem before).second = (part problem turn).first := by
              simp only [part, before, same, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.sub_sub]
            rw [same_] at answer
            refine ⟨⟨?_, .inr (.inr ?_)⟩, ⟨?_, .inr (.inr ?_)⟩, ?_, .inr (.inl ?_)⟩
            · exact (finished_part problem before _ (-3) (by omega) (by omega)).trans (Subtracting.now_cell few)
            · exact earlier (-3) (by omega) (by omega)
            · rw [show 7 * (last : Int) + -3 + 6 = 7 * (before.val : Int) + 3 from at_ 6]
              exact (finished_part problem before _ 3 (by omega) (by omega)).trans answer
            · rw [show 7 * (last : Int) + -3 + 6 = 7 * (last : Int) + 3 by omega]; exact earlier 3 (by omega) (by omega)
            · rw [show 7 * (last : Int) + -3 + 11 = 7 * (turn.val : Int) + 1 by omega]
              exact (finished_part problem turn _ 1 (by omega) (by omega)).trans bottom
            · rw [show 7 * (last : Int) + -3 + 11 = 7 * (turn.val : Int) + 1 by omega, given_at, ite_eq_left ⟨turn, turn.isLt, .inr ⟨column, few, .inl rfl⟩⟩]
              rw [(finished_part problem turn _ 1 (by omega) (by omega)).trans bottom]; simp
      · exact absurd ⟨turn, turn.isLt, .inr ⟨column, few, .inl rfl⟩⟩ hidden
    · obtain ⟨from_, sees, target, mark, rule, there, looks⟩ := Subtracting.cue due
      have member : see sees target mark ∈ Subtracting.inSteps := rule ▸ Subtracting.all_enough _ due
      have cue := (holds problem).cue (subtracting_keeps member) (part := turn) (place := from_) fun look inside => (looks look inside).1
      refine ⟨sees, target, mark, shift (corner problem turn) from_, List.mem_append_left _ member, ?_, fun look inside => ⟨(cue look inside).1, ?_⟩⟩
      · simp only [shift, corner, Prod.mk.injEq] at there ⊢; omega
      · obtain ⟨_, low', high'⟩ := cue look inside
        have nonzero : row ≠ 0 := by obtain ⟨_, _, _⟩ := Subtracting.mem_blanks.mp due; omega
        have where_ : shift (shift (corner problem turn) from_) look.1 = ((shift from_ look.1).1, 7 * (turn.val : Int) + (shift from_ look.1).2) := by
          simp only [shift, corner, Prod.mk.injEq]; omega
        have order : (shift from_ look.1).2 = 0 ∨ Subtracting.rank (shift from_ look.1) < Subtracting.rank (x, row) →
            Before (shift (shift (corner problem turn) from_) look.1) (x, 7 * (turn.val : Int) + row) := by
          intro first
          rw [Before, where_, key_part _ _ _ low' high', key_part _ _ _ low high, ite_eq_right nonzero]
          refine Prod.Lex.right _ ?_
          split
          · omega
          · exact Nat.succ_lt_succ (first.resolve_left ‹_›)
        obtain ⟨belongs, given | ⟨_, less⟩⟩ := looks look inside
        · by_cases top : (shift from_ look.1).2 = 0
          · exact .inr (.inr (order (.inl top)))
          · refine .inr (.inl ?_)
            have seen := (cue look inside).1
            rw [given_at, ite_eq_left, seen]
            · obtain ⟨_, _, _, _, _, near, _⟩ := subtracting_keeps member
              intro none_; exact (near _ inside).1 none_
            · rw [where_]
              generalize shift from_ look.1 = spot at given top
              obtain ⟨x', y'⟩ := spot
              simp only [Subtracting.givenSites, List.mem_cons, List.mem_flatMap, List.mem_range, Prod.mk.injEq, Subtracting.site, List.not_mem_nil, or_false] at given
              rcases given with ⟨rfl, rfl⟩ | ⟨column, few, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact absurd rfl top
              · exact absurd rfl top
              · exact ⟨turn, turn.isLt, .inr ⟨column, few, .inl rfl⟩⟩
        · exact .inr (.inr (order (.inr less)))

/-- What is left in the end is in the answer row of the last subtraction. -/
theorem last_row (problem : Problem) {last column : Nat} (is_ : problem.times = last + 1) (few : column < problem.size) :
    finished problem (-1 - (column : Int), 7 * (last : Int) + 3) = some (digit (digitOf (problem.start - problem.times * problem.amount) column)) := by
  refine (finished_part problem ⟨last, by omega⟩ _ 3 (by omega) (by omega)).trans ((Subtracting.answer_right (part problem ⟨last, by omega⟩) few).trans ?_)
  simp only [part, is_, Nat.add_mul, Nat.one_mul, Nat.sub_sub]

/-- However the learner goes about it, the work ends with what is left. -/
theorem repeating_right (problem : Problem) {last : Nat} (is_ : problem.times = last + 1) :
    ∃ count, EndsRight (steps (Subtracting.inSteps ++ copying))
      (fun page => (List.range problem.size).all fun column => page.at (-1 - (column : Int), 7 * (last : Int) + 3) =
        some (digit (digitOf (problem.start - problem.times * problem.amount) column))) count ⟨page problem, []⟩ :=
  (fills problem).settles.ends fun now ends => by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, ends]
    exact fun column few => last_row problem is_ few

end Ink.Repeating
