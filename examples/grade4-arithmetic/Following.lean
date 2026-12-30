import Ledger

/-! The work follows the phases. See `Ledger.lean` for the rules and the finished page. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Ledger

open Decimal Columns Columns.Mark Together

namespace Run

variable {run : Run} {phases : List (Nat × Phase)} (follows : run.Follows phases)

theorem top_site {turn : Nat} {x far : Int} {row : Nat} : Place.site (spot turn x 0) (.top far row) = (x + far, (row : Int)) := rfl

/-- What the line at the top says about a column. -/
theorem of_line {x : Int} {mark : Mark} (here : run.final (x, 0) = some mark) (never : Outside mark) :
    x = 0 ∧ mark = edge ∨ x ≠ 0 ∧ x = -run.places - 1 ∧ mark = corner ∨ x ≠ 0 ∧ x ≠ -run.places - 1 ∧ run.Wide x ∧ mark = line := by
  obtain ⟨wide, _⟩ := final_some here (near_of here never)
  have wide : run.Wide x := wide
  have here := (final_top (run := run) (row := 0) wide (by omega)).symm.trans here
  rcases top_cases here with ⟨_, is_ | is_ | is_⟩ | ⟨some_, _⟩
  · exact .inl is_
  · exact .inr (.inl is_)
  · exact .inr (.inr ⟨is_.1, is_.2.1, wide, is_.2.2⟩)
  · omega

theorem line_edge : run.final (0, 0) = some edge := by
  have := final_top (run := run) (x := 0) (row := 0) (by omega) (by omega)
  exact this.trans (by simp [top])
theorem line_corner : run.final (-run.places - 1, 0) = some corner := by
  have := final_top (run := run) (x := -run.places - 1) (row := 0) (by omega) (by omega)
  exact this.trans (by simp [top]; omega)
theorem line_inside {x : Int} (inside : run.Inside x) : run.final (x, 0) = some line := by
  have := final_top (run := run) (x := x) (row := 0) (by omega) (by omega)
  exact this.trans (by simp only [top, ite_true]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])

theorem Inside.of_line {x : Int} (here : run.final (x, 0) = some line) : run.Inside x := by
  rcases Run.of_line here no_letter with ⟨_, is_⟩ | ⟨_, _, is_⟩ | ⟨one, two, wide, _⟩
  · cases is_
  · cases is_
  · omega

theorem of_edge {x : Int} (here : run.final (x, 0) = some edge) : x = 0 := by
  rcases Run.of_line here no_letter with ⟨is_, _⟩ | ⟨_, _, is_⟩ | ⟨_, _, _, is_⟩ <;> first | exact is_ | cases is_
theorem of_corner {x : Int} (here : run.final (x, 0) = some corner) : x = -run.places - 1 := by
  rcases Run.of_line here no_letter with ⟨_, is_⟩ | ⟨_, is_, _⟩ | ⟨_, _, _, is_⟩ <;> first | exact is_ | cases is_

/-! What has to be there before a square can be filled. -/

theorem needs_top {x : Int} {row : Nat} (few : row < 16) (other : Site) : ¬ run.needs (x, (row : Int)) other := by
  rintro (⟨turn, _, _, _, same, _⟩ | ⟨turn, _, _, ⟨_, _, _, same, _⟩ | ⟨_, _, same, _⟩⟩) <;> simp only [spot, Prod.mk.injEq] at same <;> omega

theorem needs_spot {turn : Nat} {x row : Int} (low : 0 ≤ row) (high : row < 18) {other : Site} (need : run.needs (spot turn x row) other) (near : x < 8 := by omega) :
    (row = 17 ∧ ∃ x' row', other = spot turn x' row' ∧ run.Inside x' ∧ x' ≤ x ∧ (row' = 13 ∨ row' = 14)) ∨
    (10 ≤ row ∧ row ≤ 16 ∧ ¬ (run.Inside x ∧ (row = 13 ∨ row = 14)) ∧ (run.Number turn other ∨ ¬ (x = 0 ∧ row = 13) ∧ other = spot turn 0 13)) := by
  obtain ⟨turn', _, _, _, same, _⟩ | ⟨turn', _, _, ⟨x', x'', row', same, is_, rest⟩ | ⟨x', row', same, low', high', rest⟩⟩ := need
  · simp only [spot, Prod.mk.injEq] at same; omega
  · obtain ⟨rfl, rfl, rfl⟩ := spot_same low high (by omega) (by omega) same
    exact .inl ⟨rfl, x'', row', is_, rest⟩
  · obtain ⟨rfl, rfl, rfl⟩ := spot_same low high (by omega) (by omega) same
    exact .inr ⟨low', high', rest⟩

/-- Most squares need nothing. -/
theorem needs_nothing {turn : Nat} {x row : Int} (low : 0 ≤ row) (high : row < 36) (free : row < 10 ∨ 18 ≤ row ∧ row < 28 ∨ (run.Inside x ∧ (row = 13 ∨ row = 14))) (other : Site) (near : x < 8 := by omega) :
    ¬ run.needs (spot turn x row) other := by
  intro need
  by_cases more : row < 18
  · rcases needs_spot low more need with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  · have : spot turn x row = spot (turn + 1) x (row - 18) := Prod.ext rfl (by simp only [spot]; omega)
    rw [this] at need
    rcases needs_spot (by omega) (by omega) need with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega

theorem next_spot {turn : Nat} {x row : Int} : spot turn x (18 + row) = spot (turn + 1) x row := Prod.ext rfl (by simp only [spot]; omega)

theorem shown_spot {turn : Nat} {x row : Int} (some_ : 0 < row) (near : x < 8 := by omega) : run.shown (spot turn x row) = none := by
  unfold shown; refine ite_eq_right fun printed => ?_
  rcases printed with ⟨here, _⟩ | ⟨_, here, _⟩ | same | ⟨far, _⟩
  · simp only [spot] at here; omega
  · simp only [spot] at here; omega
  · simp only [spot, Prod.mk.injEq] at same; omega
  · simp only [spot] at far; omega

/-- The work goes on after a phase that says so. -/
theorem goes_more (follows : run.Follows phases) {turn : Nat} {what : Phase} (made : turn ≤ run.last) (is_ : what = run.what turn) (some_ : what.goes ≠ .stop ∨ what.next ≠ []) : turn < run.last := by
  subst is_
  refine Nat.lt_of_le_of_ne made fun last => ?_
  subst last; rcases some_ with some_ | some_
  · exact some_ follows.stops.1
  · exact some_ follows.stops.2

/-! The text. -/

section Text

include follows

theorem writes_more {turn turn' : Nat} (less : turn ≤ turn') (made : turn' ≤ run.last) : run.writes turn ≤ run.writes turn' := by
  induction turn' with
  | zero => obtain rfl : turn = 0 := by omega
            exact Nat.le_refl _
  | succ turn' ih =>
    by_cases same : turn = turn' + 1
    · subst same; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (by rw [follows.writer turn' (by omega)]; exact Nat.le_add_right _ _)

/-- A text always starts with something that is printed. -/
theorem text_starts (some_ : run.text ≠ []) : 0 < run.writes 0 := by
  rcases follows.wrote 0 (List.length_pos_iff.mpr some_) with less | ⟨made, zero, put⟩
  · exact less
  · obtain ⟨put, is_⟩ := Option.isSome_iff_exists.mp put
    have := (follows.puts _ made put is_).1; omega

/-- What is written in the text before a frame is written early enough. -/
theorem text_rank {turn index : Nat} (less : index < run.writes (turn + 1)) (inside : index < run.text.length) : run.rank (8 + index, 0) < run.base (turn + 1) := by
  have zero : 0 < run.base (turn + 1) := Nat.lt_of_lt_of_le (by simp only [wide]; omega) (run.base_less (Nat.succ_pos turn))
  rw [rank_text]
  split
  · exact zero
  · rename_i late
    rcases follows.wrote index inside with printed | ⟨made', at_, _⟩
    · omega
    · have early : run.wrote index < turn + 1 := by
        refine Nat.lt_of_not_le fun more => ?_
        have := writes_more follows more made'; omega
      have := run.base_less early
      have wide_ : run.wide = run.places + 2 := rfl
      omega

variable {now : Page Mark} (going_ : run.Going now.at)
include going_

/-- Whoever gets to the note for writing finds the mark before it. -/
theorem before_there {turn : Nat} (made : turn ≤ run.last) (some_ : run.text ≠ []) (there : now.at (spot turn (8 + run.writes turn) 0) ≠ none) : now.at (7 + (run.writes turn : Int), 0) ≠ none := by
  cases turn with
  | zero =>
    have pos := text_starts follows some_
    have inside : run.writes 0 - 1 < run.text.length := by have := follows.asked; omega
    have := is_there going_ (site := (8 + ((run.writes 0 - 1 : Nat) : Int), 0)) (.inr (.inr (.inr ⟨by simp only; omega, .inl ⟨rfl, by simp only; omega⟩⟩))) (text_final (List.getElem?_eq_getElem inside))
    rw [show (7 + (run.writes 0 : Int)) = 8 + ((run.writes 0 - 1 : Nat) : Int) by omega, this]; simp
  | succ turn =>
    refine going_.after _ there ?_ _ (.inl ⟨turn + 1, made, by omega, some_, rfl, rfl⟩)
    unfold shown; refine ite_eq_right fun printed => ?_
    rcases printed with ⟨here, _⟩ | ⟨_, here, _⟩ | same | ⟨_, ⟨same, _⟩ | same | same⟩
    · simp only [spot] at here; omega
    · simp only [spot] at here; omega
    · simp only [spot, Prod.mk.injEq] at same; omega
    all_goals simp only [spot] at same; omega

theorem slot_to {turn : Nat} {x : Int} (seen : writer.mark now (spot turn x 0) = some head) : slot.to now (spot turn x 0) = (8 + (run.writes turn : Int), 0) := by
  obtain ⟨made, some_, there, to_⟩ := to_head going_ (by omega) (by omega) seen
  rw [ite_eq_left rfl] at there to_
  have before := before_there follows going_ made some_ (by rw [there]; simp)
  simp only [slot, writer, List.cons_append, List.nil_append, Path.to, to_, Option.getD_some]
  have beside_ : (Goes.beside .back .level).to now (spot turn (8 + (run.writes turn : Int)) 0) = some (7 + (run.writes turn : Int), 16 + 18 * (turn : Int) + 0) := by
    simp only [Goes.to, spot, Side.value, Option.some.injEq, Prod.mk.injEq]; omega
  rw [beside_, Option.getD_some, text_up going_ (by omega) before, Option.getD_some]
  simp only [Goes.to, Side.value, Option.getD_some, Prod.mk.injEq]; omega

omit follows in
theorem up_text {turn : Nat} {x row : Int} (low : 0 ≤ row) (there : now.at (x, 0) ≠ none) : Path.mark now (spot turn x row) [.last .up] = now.at (x, 0) := by
  rw [Path.mark, spot, text_up going_ (by omega) there]; rfl

omit follows going_ in
theorem reader_to_row (here : Int) (turn : Nat) : (walk (reach (0, 4)) (0, 4)).to now (spot turn here 0) = spot turn here 4 := by
  rw [Path.to_far now (walk_far rfl)]; simp only [shift, spot, Prod.mk.injEq]; omega

omit follows in
theorem to_reader {turn : Nat} {x : Int} (seen : reader.mark now (spot turn x 0) = some head) : turn ≤ run.last ∧ run.text ≠ [] ∧ reader.to now (spot turn x 0) = spot turn (8 + (run.reads turn : Int)) 4 := by
  rw [reader, mark_append _ _ (List.cons_ne_nil _ _), reader_to_row] at seen
  obtain ⟨made, some_, _, to_⟩ := to_head going_ (by omega) (by omega) seen
  rw [ite_eq_right (by omega)] at to_
  refine ⟨made, some_, ?_⟩
  rw [reader, to_append, reader_to_row, Path.to, to_]; rfl

omit follows in
theorem to_writer {turn : Nat} {x : Int} (seen : writer.mark now (spot turn x 0) = some head) : turn ≤ run.last ∧ run.text ≠ [] ∧ writer.to now (spot turn x 0) = spot turn (8 + (run.writes turn : Int)) 0 ∧
    now.at (spot turn (8 + (run.writes turn : Int)) 0) = some head := by
  obtain ⟨made, some_, there, to_⟩ := to_head going_ (by omega) (by omega) seen
  rw [ite_eq_left rfl] at there to_
  refine ⟨made, some_, ?_, there⟩
  rw [writer, Path.to, to_]; rfl

omit follows in
theorem reader_seen {turn : Nat} {x : Int} (near : x < 8) (there : now.at (spot turn (8 + (run.reads turn : Int)) 4) = some head) :
    reader.mark now (spot turn x 0) = some head ∧ reader.to now (spot turn x 0) = spot turn (8 + (run.reads turn : Int)) 4 := by
  have to_ := head_last going_ (turn := turn) (x := x) (row := 4) near (by omega) (by omega) (by rw [ite_eq_right (by omega)]; exact there)
  rw [ite_eq_right (by omega)] at to_
  constructor
  · rw [reader, mark_append _ _ (List.cons_ne_nil _ _), reader_to_row, Path.mark, to_]; exact there
  · rw [reader, to_append, reader_to_row, Path.to, to_]; rfl

omit follows in
theorem writer_seen {turn : Nat} {x : Int} (near : x < 8) (there : now.at (spot turn (8 + (run.writes turn : Int)) 0) = some head) :
    writer.mark now (spot turn x 0) = some head ∧ writer.to now (spot turn x 0) = spot turn (8 + (run.writes turn : Int)) 0 := by
  have to_ := head_last going_ (turn := turn) (x := x) (row := 0) near (by omega) (by omega) (by rw [ite_eq_left rfl]; exact there)
  rw [ite_eq_left rfl] at to_
  constructor
  · rw [writer, Path.mark, to_]; exact there
  · rw [writer, Path.to, to_]; rfl

end Text

/-- Only the column of its 1 shows which digit a marker is for. -/
theorem marker_place {place column : Nat} (one : digitOf (10 ^ place) column = 1) : column = place := by
  rw [← Nat.one_mul (10 ^ place)] at one
  rcases Nat.lt_trichotomy column place with less | same | more
  · rw [digit_low _ less] at one; cases one
  · exact same
  · obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_lt more
    rw [Nat.add_assoc, digit_high, digit_beyond (by decide)] at one; cases one

theorem marker_digit (place : Nat) : digitOf (10 ^ place) place = 1 := by
  have := digit_at_place 1 place
  rw [Nat.one_mul] at this; exact this

section Right

variable {page : Page Mark} (question : page.at = run.shown)
include follows question

/-- Each phase only writes what belongs. -/
theorem copy_right {name : Nat} {source : Source} {target : Place}
    (right : ∀ turn ≤ run.last, ∀ x, run.Inside x → name = run.name turn → ∃ number, run.Finds turn source number ∧ (∀ far row, target = .top far row → run.Wide (x + far)) ∧
      run.final (target.site (spot turn x 0)) = write x number ∧ ∀ other, ¬ run.needs (target.site (spot turn x 0)) other) :
    ∀ step ∈ copy name source target, step.StaysRight page run.final run.needs := by
  intro step member
  obtain ⟨⟨looks, value⟩, listed, rfl⟩ := List.mem_map.mp member
  refine anchored_right question (source_close listed) fun now going_ turn made x wide same seen => ?_
  have above := going_.right _ _ (seen _ (.head _))
  rw [top_site, Int.add_zero] at above
  have inside := Inside.of_line above
  obtain ⟨number, finds, good, belongs, free⟩ := right turn made x inside same
  refine ⟨good, belongs.trans ?_, fun other need => absurd need (free other)⟩
  rw [write, source_right follows made inside finds listed fun look inside => going_.right _ _ (seen look (.tail _ inside))]

omit follows question in
theorem only_once {Key : Type} : ∀ {table : List (Key × Nat)} {value : Key} {one other : Nat}, (table.map (·.1)).Nodup → (value, one) ∈ table → (value, other) ∈ table → one = other
  | (value', next) :: table, value, one, other, once, first, second => by
    rw [List.map_cons, List.nodup_cons] at once
    rcases List.mem_cons.mp first with first | first <;> rcases List.mem_cons.mp second with second | second
    · cases first; cases second; rfl
    · cases first; exact absurd (List.mem_map.mpr ⟨_, second, rfl⟩) once.1
    · cases second; exact absurd (List.mem_map.mpr ⟨_, first, rfl⟩) once.1
    · exact only_once once.2 first second

theorem numberRules_right {name : Nat} {what : Phase} (known : (name, what) ∈ phases) : ∀ step ∈ numberRules name what, step.StaysRight page run.final run.needs := by
  have only : ∀ {turn : Nat}, turn ≤ run.last → name = run.name turn → what = run.what turn := fun made same => follows.only _ made _ (same ▸ known)
  have more : ∀ {turn : Nat}, turn ≤ run.last → what = run.what turn → (what.goes ≠ .stop ∨ what.next ≠ []) → turn < run.last := goes_more follows
  intro step member
  simp only [numberRules, List.mem_append] at member
  rcases member with ((((member | member) | member) | member) | member) | member
  · simp only [begin_, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> refine anchored_right question (by near_looks) fun now going_ turn made x wide same seen => ?_ <;>
      have above := going_.right _ _ (seen _ (.head _)) <;> rw [top_site] at above
    · have := Inside.of_line above
      refine ⟨nofun, ?_, fun other need => ?_⟩
      · rw [near_site, phase_at made (by omega), same]
      · rw [near_site] at need; exact absurd need (needs_nothing (by omega) (by omega) (by omega) _)
    · have := of_corner above
      refine ⟨nofun, ?_, fun other need => ?_⟩
      · rw [near_site, phase_at made (by omega), same]
      · rw [near_site] at need; exact absurd need (needs_nothing (by omega) (by omega) (by omega) _)
    · have := of_corner above
      refine ⟨nofun, ?_, fun other need => ?_⟩
      · rw [near_site, this]; exact front_at made
      · rw [near_site] at need; exact absurd need (needs_nothing (by omega) (by omega) (by omega) _)
  · cases is_ : what.op with
    | none => rw [is_] at member; cases member
    | some op =>
      obtain ⟨kind, first, second⟩ := op
      have found : ∀ {turn : Nat}, turn ≤ run.last → name = run.name turn → ∃ calculation, run.calculation turn = some calculation ∧ calculation.kind = kind ∧
          calculation.places = run.places ∧ run.Finds turn first calculation.first ∧ run.Finds turn second calculation.second := by
        intro turn made same
        have := follows.op turn made
        rw [← only made same, is_] at this
        cases here : run.calculation turn with
        | none => rw [here] at this; exact this.elim
        | some calculation => rw [here] at this; exact ⟨calculation, rfl, this.1, this.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1⟩
      rw [is_] at member
      simp only [setUp, List.mem_cons, List.mem_append] at member
      rcases member with rfl | rfl | member | member
      · refine anchored_right question (by near_looks) fun now going_ turn made x wide same seen => ?_
        have above := going_.right _ _ (seen _ (.head _))
        rw [top_site] at above
        have := of_corner above
        obtain ⟨calculation, some_, _⟩ := found made same
        refine ⟨nofun, ?_, fun other need => ?_⟩
        · rw [near_site]; exact ready_at made (by simp [some_]) (by omega) (by omega)
        · rw [near_site] at need
          rcases needs_spot (by omega) (by omega) need with ⟨_, _, _, _, _, _, _⟩ | ⟨_, _, _⟩ <;> omega
      · refine anchored_right question (by near_looks) fun now going_ turn made x wide same seen => ?_
        have above := going_.right _ _ (seen _ (.head _))
        rw [top_site] at above
        have := of_edge above
        obtain rfl : x = 0 := by omega
        obtain ⟨calculation, some_, rfl, places, _⟩ := found made same
        have over := seen _ (.tail _ (.head _))
        rw [near_site] at over ⊢
        refine ⟨nofun, ?_, fun other need => ?_⟩
        · have := calculation_at (site := (0, 0)) made some_ places (by simp only; omega)
          rw [shift_zero, calculation.sign_at] at this; exact this
        · rcases needs_spot (by omega) (by omega) need with ⟨_, _⟩ | ⟨_, _, _, ⟨x', row', rfl, inside, row⟩ | ⟨off, _⟩⟩
          · omega
          · refine going_.after _ (by rw [over]; simp) (shown_spot (by omega)) _ (.inr ⟨turn, made, by simp [some_], .inl ⟨_, x', row', rfl, rfl, inside, by omega, row⟩⟩)
          · exact absurd ⟨rfl, rfl⟩ off
      · refine copy_right follows question (fun turn made x inside same => ?_) step member
        obtain ⟨calculation, some_, _, places, finds, _⟩ := found made same
        refine ⟨_, finds, nofun, ?_, fun other need => ?_⟩
        · have := calculation_at (site := (x, 0)) made some_ places (by simp only; omega)
          rw [calculation.first_at (by omega) (by omega)] at this
          rw [near_site]; refine Eq.trans (congrArg _ ?_) this
          simp only [shift, spot, Prod.mk.injEq]; omega
        · rw [near_site] at need; exact absurd need (needs_nothing (by omega) (by omega) (.inr (.inr ⟨by omega, .inl rfl⟩)) _)
      · refine copy_right follows question (fun turn made x inside same => ?_) step member
        obtain ⟨calculation, some_, _, places, _, finds⟩ := found made same
        refine ⟨_, finds, nofun, ?_, fun other need => ?_⟩
        · have := calculation_at (site := (x, 1)) made some_ places (by simp only; omega)
          rw [calculation.second_at (by omega) (by omega)] at this
          rw [near_site]; refine Eq.trans (congrArg _ ?_) this
          simp only [shift, spot, Prod.mk.injEq]; omega
        · rw [near_site] at need; exact absurd need (needs_nothing (by omega) (by omega) (.inr (.inr ⟨by omega, .inr rfl⟩)) _)
  · cases is_ : what.goes with
    | stop => rw [is_] at member; cases member
    | on next =>
      rw [is_] at member
      cases List.mem_singleton.mp member
      refine anchored_right question (by near_looks) fun now going_ turn made x wide same seen => ?_
      have less := more made (only made same) (.inl (by simp [is_]))
      have goes := follows.goes turn less
      rw [← only made same, is_] at goes
      refine ⟨nofun, ?_, fun other need => ?_⟩
      · rw [near_site, show (18 : Int) = 18 + 0 from rfl, next_spot, phase_at (by omega) (by omega), goes]
      · rw [near_site] at need; exact absurd need (needs_nothing (by omega) (by omega) (by omega) _)
    | compared next =>
      rw [is_] at member
      obtain ⟨which, _, rfl⟩ := List.mem_map.mp member
      refine anchored_right question (by near_looks) fun now going_ turn made x wide same seen => ?_
      have less := more made (only made same) (.inl (by simp [is_]))
      have goes := follows.goes turn less
      rw [← only made same, is_] at goes
      obtain ⟨first, second, one, two, goes⟩ := goes
      have above := going_.right _ _ (seen _ (.head _))
      rw [top_site] at above
      have := of_edge above
      have note := going_.right _ _ (seen _ (.tail _ (.head _)))
      obtain rfl : x = 0 := by omega
      rw [near_site, noted_at made (by have := follows.some_; omega) one two] at note
      cases note
      refine ⟨nofun, ?_, fun other need => ?_⟩
      · rw [near_site, show (18 : Int) = 18 + 0 from rfl, next_spot, phase_at (by omega) (by omega), goes]; simp
      · rw [near_site] at need; exact absurd need (needs_nothing (by omega) (by omega) (by omega) _)
    | back index table place =>
      rw [is_] at member
      obtain ⟨⟨value, next⟩, listed, rfl⟩ := List.mem_map.mp member
      refine anchored_right question (by near_looks) fun now going_ turn made x wide same seen => ?_
      have less := more made (only made same) (.inl (by simp [is_]))
      have goes := follows.goes turn less
      rw [← only made same, is_] at goes
      obtain ⟨few, inside, once, number, there, goes⟩ := goes
      have above := going_.right _ _ (seen _ (.head _))
      rw [top_site] at above
      have := of_edge above
      have some_ := follows.some_
      have low : 1 ≤ rowOf index ∧ rowOf index < 10 := by simp only [rowOf]; split <;> omega
      have note := going_.right _ _ (seen _ (.tail _ (.head _)))
      obtain rfl : x = 0 := by omega
      rw [near_site, reg_at made (by omega) few, ite_eq_left (by omega), there] at note
      have value_ : value = digitOf number place := by
        have := Option.some.inj note
        rw [show (-1 - ((0 : Int) + (-1 - place))).toNat = place by omega] at this
        injection this with this; exact this.symm
      subst value_
      refine ⟨nofun, ?_, fun other need => ?_⟩
      · rw [near_site, show (18 : Int) = 18 + 0 from rfl, next_spot, phase_at (by omega) (by omega), only_once once goes listed]
      · rw [near_site] at need; exact absurd need (needs_nothing (by omega) (by omega) (by omega) _)
    | read table => rw [is_] at member; cases member
    | seen row value table =>
      rw [is_] at member
      obtain ⟨⟨place, next⟩, listed, rfl⟩ := List.mem_map.mp member
      refine anchored_right question (by near_looks) fun now going_ turn made x wide same seen => ?_
      have less := more made (only made same) (.inl (by simp [is_]))
      have goes := follows.goes turn less
      rw [← only made same, is_] at goes
      obtain ⟨few, _, once, place', there, goes⟩ := goes
      have above := going_.right _ _ (seen _ (.head _))
      rw [top_site] at above
      have := of_edge above
      obtain rfl : x = 0 := by omega
      have note := going_.right _ _ (seen _ (.tail _ (.head _)))
      obtain ⟨some_, _, none_, _⟩ := follows.said row _ there
      rw [top_site] at note
      have wide_ := (final_some note (by simp only; omega)).1
      rw [final_top (by simpa using wide_) few] at note
      rcases top_cases note with ⟨zero, _⟩ | ⟨_, _, ⟨_, is_, _⟩ | ⟨_, place_, value_, is_, at_, _⟩⟩
      · omega
      · rw [none_] at is_; cases is_
      cases there.symm.trans is_
      obtain rfl : place = place' := by omega
      refine ⟨nofun, ?_, fun other need => ?_⟩
      · rw [near_site, show (18 : Int) = 18 + 0 from rfl, next_spot, phase_at (by omega) (by omega), only_once once goes listed]
      · rw [near_site] at need; exact absurd need (needs_nothing (by omega) (by omega) (by omega) _)
  · obtain ⟨⟨index, source⟩, inside_, member⟩ := List.mem_flatMap.mp member
    refine copy_right follows question (fun turn made x inside same => ?_) step member
    have is_ := only made same
    have less := more made is_ (.inr (List.ne_nil_of_mem inside_))
    obtain ⟨few, number, there, finds⟩ := follows.next turn less index source (is_ ▸ inside_)
    have row : 1 ≤ rowOf index ∧ rowOf index < 10 := by simp only [rowOf]; split <;> omega
    refine ⟨number, finds, nofun, ?_, fun other need => ?_⟩
    · change run.final (Place.site (spot turn x 0) (.near 0 (18 + rowOf index))) = _
      rw [near_site, next_spot, reg_at (by omega) (by omega) few, Int.add_zero, ite_eq_left inside, there, Option.bind_some]
    · rw [near_site] at need
      have need : run.needs (spot turn (x + 0) (18 + rowOf index)) other := need
      exact absurd need (needs_nothing (by omega) (by omega) (.inr (.inl (by omega))) _)
  · obtain ⟨⟨row, source⟩, inside_, member⟩ := List.mem_flatMap.mp member
    refine copy_right follows question (fun turn made x inside same => ?_) step member
    have is_ := only made same
    obtain ⟨_, few, _, number, there, finds⟩ := follows.writes turn made row source (is_ ▸ inside_)
    refine ⟨number, finds, fun far row same => by cases same; omega, ?_, fun other need => ?_⟩
    · rw [top_site, Int.add_zero]; exact (form_at follows inside there).1
    · rw [top_site] at need; exact needs_top few _ need
  · obtain ⟨⟨row, place, value⟩, inside_, rfl⟩ := List.mem_map.mp member
    refine anchored_right question (by near_looks) fun now going_ turn made x wide same seen => ?_
    have above := going_.right _ _ (seen _ (.head _))
    rw [top_site] at above
    have := of_edge above
    obtain rfl : x = 0 := by omega
    have is_ := only made same
    have some_ := follows.some_
    obtain ⟨_, few, there⟩ := follows.says turn made row _ (is_ ▸ inside_)
    obtain ⟨_, _, none_, fits, _⟩ := follows.said row _ there
    simp only at fits
    simp only
    refine ⟨fun far row same => by cases same; omega, ?_, fun other need => ?_⟩
    · rw [top_site, final_top (by omega) few, top, ite_eq_right (by omega), ite_eq_left (by omega), none_, there, Option.bind_some, ite_eq_left (by simp only; omega)]
    · rw [top_site] at need; exact absurd need (needs_top few _)

omit follows question in
theorem of_reg {turn index value : Nat} {x : Int} (made : turn ≤ run.last) (few : index < 7) (here : run.final (spot turn x (rowOf index)) = some (digit value)) :
    run.Inside x ∧ ∃ number, run.regs turn index = some number ∧ value = digitOf number (-1 - x).toNat := by
  have wide : run.Wide x := (final_some here (near_spot here (by simp only [rowOf]; split <;> omega) (by simp only [rowOf]; split <;> omega) (by simp only [rowOf]; split <;> omega))).1
  rw [reg_at made wide few] at here
  split at here
  · obtain ⟨number, is_, here⟩ := Option.bind_eq_some_iff.mp here
    cases here; exact ⟨by assumption, number, is_, rfl⟩
  · cases here

omit follows question in
theorem from_spot {turn : Nat} {x row far down : Int} : shift (spot turn x row) (far, down) = spot turn (x + far) (row + down) :=
  Prod.ext rfl (by simp only [shift, spot]; omega)

theorem goingOver_right : ∀ step ∈ goingOver, step.StaysRight page run.final run.needs := by
  intro step member
  obtain ⟨first, _, member⟩ := List.mem_flatMap.mp member
  obtain ⟨second, _, rfl⟩ := List.mem_map.mp member
  refine Belongs.fits ?_ ⟨_, .head _⟩
  rw [question]
  intro now going_ place seen empty
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
  obtain ⟨here, one, two⟩ := seen
  obtain ⟨turn, made, at_, wide, left_, some_⟩ := of_ready (going_.right _ _ here)
  obtain ⟨x, y⟩ := place
  simp only at at_ wide left_
  rw [at_] at here one two empty ⊢
  rw [from_spot] at one two ⊢
  obtain ⟨calculation, is_⟩ := Option.isSome_iff_exists.mp some_
  have same := follows.places_same made is_
  have inside : run.Inside (x + 1) := by
    refine ⟨by omega, Classical.byContradiction fun more => ?_⟩
    have zero : x + 1 = 0 := by omega
    have := calculation_at (site := (0, 0)) made is_ same (by simp only; omega)
    rw [shift_zero, calculation.sign_at, ← zero, show (13 : Int) = 17 + -4 from rfl, going_.right _ _ one] at this
    cases calculation <;> cases this
  refine ⟨ready_at made some_ (by omega) (by omega), fun other need => ?_⟩
  rcases needs_spot (by omega) (by omega) need with ⟨_, x', row', rfl, inside', before, row⟩ | ⟨_, _, _⟩
  · by_cases old : x' ≤ x
    · exact going_.after _ (by rw [here]; simp) (shown_spot (by omega)) _ (.inr ⟨turn, made, some_, .inl ⟨_, x', row', rfl, rfl, inside', old, row⟩⟩)
    · obtain rfl : x' = x + 1 := by omega
      rcases row with rfl | rfl
      · rw [show (13 : Int) = 17 + -4 from rfl, one]; simp
      · rw [show (14 : Int) = 17 + -3 from rfl, two]; simp
  · omega

theorem comparing_right : ∀ step ∈ comparing, step.StaysRight page run.final run.needs := by
  have free : ∀ {turn : Nat} {x : Int} {now : Site → Option Mark}, x < 8 → ∀ other : Site, run.needs (spot turn x 3) other → now other ≠ none := fun near other need =>
    absurd need (needs_nothing (by omega) (by omega) (by omega) _)
  intro step member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨first, _, member⟩ := List.mem_flatMap.mp member
    obtain ⟨second, _, rfl⟩ := List.mem_map.mp member
    refine Belongs.fits ?_ ⟨_, .head _⟩
    rw [question]
    intro now going_ place seen empty
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
    obtain ⟨here, one, two⟩ := seen
    obtain ⟨turn, made, at_, noted_⟩ := of_noted (going_.right _ _ here)
    obtain ⟨x, y⟩ := place
    simp only at at_ noted_
    rw [at_, from_spot] at one two
    rw [at_, from_spot]
    obtain ⟨inside, number, is_, rfl⟩ := of_reg (index := 0) made (by omega) (going_.right _ _ one)
    obtain ⟨_, other, is', rfl⟩ := of_reg (index := 1) made (by omega) (going_.right _ _ two)
    refine ⟨(noted_at made inside is_ is').trans ?_, free (by omega)⟩
    have before : compare (number / 10 ^ ((-1 - (x + 1)).toNat + 1)) (other / 10 ^ ((-1 - (x + 1)).toNat + 1)) = .eq := by
      rw [show (-1 - (x + 1)).toNat + 1 = (-1 - x).toNat by omega]
      rcases noted_ with ⟨rfl, _⟩ | ⟨_, first', second', one', two', same⟩
      · rw [show (-1 - (-(run.places : Int) - 1)).toNat = run.places by omega, Nat.div_eq_of_lt (follows.regs_small made is_), Nat.div_eq_of_lt (follows.regs_small made is')]; rfl
      · cases one'.symm.trans is_; cases two'.symm.trans is'; exact same.symm
    rw [Dividing.compare_step, before]; rfl
  · obtain ⟨which, differs, member⟩ := List.mem_flatMap.mp member
    obtain ⟨first, _, rfl⟩ := List.mem_map.mp member
    refine Belongs.fits ?_ ⟨_, .head _⟩
    rw [question]
    intro now going_ place seen empty
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero] at seen
    obtain ⟨here, one⟩ := seen
    obtain ⟨turn, made, at_, noted_⟩ := of_noted (going_.right _ _ here)
    obtain ⟨x, y⟩ := place
    simp only at at_ noted_
    rw [at_, from_spot] at one
    rw [at_, from_spot]
    obtain ⟨inside, number, is_, rfl⟩ := of_reg (index := 0) made (by omega) (going_.right _ _ one)
    rcases noted_ with ⟨_, rfl⟩ | ⟨_, first', second', one', two', same⟩
    · simp at differs
    · refine ⟨(noted_at made inside one' two').trans ?_, free (by omega)⟩
      rw [Dividing.compare_step, show (-1 - (x + 1)).toNat + 1 = (-1 - x).toNat by omega, ← same]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at differs
      rcases differs with rfl | rfl <;> rfl

omit question in
/-- In its frame, a calculation looks as on a page of its own. -/
theorem alike {turn : Nat} {calculation : Calculation} (made : turn ≤ run.last) (is_ : run.calculation turn = some calculation) : Alike calculation.block (spot turn 0 13) run.final :=
  fun _ inside => calculation_at made is_ (follows.places_same made is_) inside

theorem calculating_right : ∀ step ∈ calculating, step.StaysRight page run.final run.needs := by
  intro step member
  /- All blocks have the same rules. -/
  have any : Block calculating Calculation.own := (Calculation.take ⟨0, 0, Nat.le_refl _, 1, width_le (by decide) (by decide)⟩).block
  obtain ⟨sees, target, mark, rfl, rooted⟩ := any.seeing step member
  obtain ⟨far, first, row, looked, own, looks_, writes_⟩ := staysIn_see (any.stays _ member)
  intro now going_ act can
  rw [question] at going_
  obtain ⟨place, seen, empty, rfl⟩ := (see_acts rooted).mp can
  obtain ⟨turn, made, row', at_, low, high, calculation, is_, here⟩ := of_own own (going_.right (shift place far) _ (seen _ looked))
  have same := follows.places_same made is_
  have some_ : (run.calculation turn).isSome := by simp [is_]
  have marked : now.at (shift place far) = some first := seen _ looked
  have here_ := going_.right _ _ marked
  have never : Outside first := ⟨fun same => by (rw [same] at own; cases own), fun letter same => by (rw [same] at own; cases letter <;> cases own)⟩
  /- The sign and both numbers are there, because this mark needs them. -/
  have not_number : ¬ (run.Inside (shift place far).1 ∧ (row' = 13 ∨ row' = 14)) := by
    rintro ⟨inside, rfl | rfl⟩
    · rw [show (13 : Int) - 13 = 0 from rfl, calculation.first_at (by omega) (by omega)] at here; rw [← Option.some.inj here] at own; cases own
    · rw [show (14 : Int) - 13 = 1 from rfl, calculation.second_at (by omega) (by omega)] at here; rw [← Option.some.inj here] at own; cases own
  have before : ∀ other, run.Number turn other ∨ other = spot turn 0 13 → now.at other ≠ none := by
    intro other due
    by_cases sign : (shift place far).1 = 0 ∧ row' = 13 ∧ other = spot turn 0 13
    · rw [sign.2.2, ← sign.2.1, ← sign.1, ← at_, marked]; simp
    · refine going_.after _ (by rw [marked]; simp) (by rw [at_]; exact shown_spot (by omega) (near_of here_ never)) _ (.inr ⟨turn, made, some_, .inr ⟨_, row', at_, low, high, not_number, ?_⟩⟩)
      rcases due with due | due
      · exact .inl due
      · exact .inr ⟨fun both => sign ⟨both.1, both.2, due⟩, due⟩
  have there : ∀ site, calculation.block.page.at site ≠ none → now.at (shift (spot turn 0 13) site) ≠ none := by
    rintro ⟨x, y⟩ here
    rcases Calculation.page_there here with ⟨rfl, rfl⟩ | ⟨left_, right_, row⟩
    · exact before _ (.inr rfl)
    · refine before _ (.inl ⟨x, 13 + y, ?_, by omega, by omega⟩)
      rw [from_spot, Int.zero_add]
  obtain ⟨belongs, inside⟩ := calculation.block.sound (alike follows made is_) going_.right there member seen empty looked own looks_ writes_ (by
    rw [at_]; simp only [spot]; omega)
  refine ⟨_, _, rfl, empty, belongs, fun other need => ?_⟩
  have at_target : shift place target = spot turn (shift place target).1 ((shift place target).2 - (spot turn 0 13).2 + 13) := Prod.ext rfl (by simp only [spot]; omega)
  have near : (shift place target).1 < 8 := near_spot (by rw [← at_target]; exact belongs) (by omega) (by omega) (by omega)
  rw [at_target] at need
  rcases needs_spot (by omega) (by omega) need with ⟨_, _⟩ | ⟨_, _, _, need | ⟨_, need⟩⟩
  · omega
  · exact before _ (.inl need)
  · exact before _ (.inr need)

/-- The rules for the text only write what belongs, too. -/
theorem textRules_right {name : Nat} {what : Phase} (known : (name, what) ∈ phases) : ∀ step ∈ textRules name what, step.StaysRight page run.final run.needs := by
  have only : ∀ {turn : Nat}, turn ≤ run.last → name = run.name turn → what = run.what turn := fun made same => follows.only _ made _ (same ▸ known)
  have low : ∀ {turn : Nat} {x : Int}, 0 < (spot turn x 0).2 := fun {turn x} => by simp only [spot]; omega
  have at_edge : ∀ {now : Page Mark} {turn : Nat} {x : Int}, run.Going now.at → (Place.top 0 0).path.mark now (spot turn x 0) = some edge → x = 0 := by
    intro now turn x going_ seen
    have := going_.right _ _ (place_seen (place := .top 0 0) (mark := edge) going_ low (fun _ _ _ => .inr no_letter) seen)
    rw [top_site, Int.add_zero] at this; exact of_edge this
  have at_near : ∀ {now : Page Mark} {turn : Nat} {x : Int} {row : Int} {mark : Mark}, run.Going now.at → (Place.near 0 row).path.mark now (spot turn x 0) = some mark → run.final (spot turn x row) = some mark := by
    intro now turn x row mark going_ seen
    have := going_.right _ _ (place_seen (place := .near 0 row) going_ low nofun seen)
    rw [near_site, Int.add_zero] at this; exact this
  have up_ : ∀ {now : Page Mark} {path : Path} {from_ : Site} {turn : Nat} {n : Nat} {row : Int} {letter : Letter}, run.Going now.at → path.to now from_ = spot turn (8 + (n : Int)) row →
      (path ++ [Goes.last .up]).mark now from_ = some letter.mark → now.at (8 + (n : Int), 0) = some letter.mark ∧ run.text[n]? = some letter := by
    intro now path from_ turn n row letter going_ to_ seen
    rw [mark_append _ _ (List.cons_ne_nil _ _), to_] at seen
    have := letter_up (x := 8 + (n : Int)) going_ (by omega) seen
    rwa [show (8 + (n : Int) - 8).toNat = n by omega] at this
  intro step member
  simp only [textRules, List.mem_append] at member
  rcases member with (member | member) | member
  · cases is_ : what.puts with
    | none => rw [is_] at member; cases member
    | some put =>
      rw [is_] at member
      simp only [Option.map_some, Option.getD_some] at member
      have puts : ∀ {turn : Nat}, turn ≤ run.last → name = run.name turn → ∃ letter, run.text[run.writes turn]? = some letter ∧ put.Says run.places (run.regs turn) letter := fun made same =>
        (follows.puts _ made put (by rw [← only made same]; exact is_)).2
      cases put with
      | letter one =>
        cases List.mem_singleton.mp member
        refine tracing_right question fun now going_ turn made x wide same seen => ?_
        obtain ⟨other, there, rfl⟩ := puts made same
        rw [slot_to follows going_ (seen _ (.tail _ (.head _)))]
        exact ⟨text_final there, fun other need => absurd need (needs_top (row := 0) (by omega) other)⟩
      | digit marker index =>
        obtain ⟨value, _, rfl⟩ := List.mem_map.mp member
        refine tracing_right question fun now going_ turn made x wide same seen => ?_
        obtain ⟨other, there, few, few', place, number, _, marker_, number_, rfl⟩ := puts made same
        have one := at_near going_ (seen _ (.head _))
        have two := at_near going_ (seen _ (.tail _ (.head _)))
        obtain ⟨_, _, is', one⟩ := of_reg made few one
        obtain ⟨_, _, is'', two⟩ := of_reg made few' two
        cases marker_.symm.trans is'
        cases number_.symm.trans is''
        rw [marker_place one.symm] at two
        subst two
        rw [slot_to follows going_ (seen _ (.tail _ (.tail _ (.head _))))]
        exact ⟨text_final there, fun other need => absurd need (needs_top (row := 0) (by omega) other)⟩
  · cases is_ : what.goes with
    | read table =>
      rw [is_] at member
      obtain ⟨⟨letter, next⟩, listed, rfl⟩ := List.mem_map.mp member
      refine tracing_right question fun now going_ turn made x wide same seen => ?_
      have less := goes_more follows made (only made same) (.inl (by simp [is_]))
      have goes := follows.goes turn less
      rw [← only made same, is_] at goes
      obtain ⟨_, once, letter', there, goes⟩ := goes
      obtain rfl := at_edge going_ (seen _ (.head _))
      obtain ⟨_, _, to_⟩ := to_reader going_ (seen _ (.tail _ (.head _)))
      obtain ⟨_, is'⟩ := up_ going_ to_ (seen _ (.tail _ (.tail _ (.head _))))
      cases there.symm.trans is'
      rw [place_to (place := .near 0 18) going_ low nofun, near_site]
      refine ⟨?_, fun other need => absurd need (needs_nothing (by omega) (by omega) (by omega) _)⟩
      rw [show (18 : Int) = 18 + 0 from rfl, next_spot, phase_at (by omega) (by omega), only_once once goes listed]
    | _ => rw [is_] at member; cases member
  · have more : ∀ {turn : Nat}, turn ≤ run.last → name = run.name turn → turn < run.last := fun made same =>
      goes_more follows made (only made same) (.inl fun stop => by rw [stop] at member; cases member)
    have member : step ∈ carryReader name what.reads :: carryWriter name what.puts := by
      cases is_ : what.goes <;> rw [is_] at member <;> first | exact member | cases member
    have next_ : ∀ {turn : Nat} {n far : Nat} {row : Int}, shift (spot turn (8 + (n : Int)) row) ((far : Int), 18) = spot (turn + 1) (8 + ((n + far : Nat) : Int)) row := by
      intro turn n far row; simp only [shift, spot, Prod.mk.injEq]; omega
    have carried : ∀ {now : Page Mark} {path : Path} {from_ : Site} {turn n : Nat} {row : Int} (far : Nat), path.to now from_ = spot turn (8 + (n : Int)) row →
        (path ++ walk (reach ((far : Int), 18)) ((far : Int), 18)).to now from_ = spot (turn + 1) (8 + ((n + far : Nat) : Int)) row := by
      intro now path from_ turn n row far to_
      rw [to_append, to_, Path.to_far now (walk_far rfl), next_]
    rcases List.mem_cons.mp member with rfl | member
    · have far_ : (if what.reads then (1 : Int) else 0) = ((if what.reads then 1 else 0 : Nat) : Int) := by split <;> rfl
      rw [carryReader, far_]
      refine tracing_right question fun now going_ turn made x wide same seen => ?_
      have less := more made same
      obtain ⟨_, some_, to_⟩ := to_reader going_ (seen _ (.tail _ (.head _)))
      have reads := follows.reads turn less
      rw [← only made same] at reads
      rw [carried _ to_, ← reads]
      refine ⟨reader_final some_ less, fun other need => ?_⟩
      rcases need with ⟨_, _, _, _, at_, _⟩ | ⟨_, _, _, ⟨_, _, _, at_, _⟩ | ⟨_, _, at_, _, _, _⟩⟩ <;> have := (spot_same (by omega) (by omega) (by omega) (by omega) at_).2.2 <;> omega
    · have right_ : ∀ {now : Page Mark} {turn : Nat}, turn < run.last → run.text ≠ [] → now.at (7 + (run.writes (turn + 1) : Int), 0) ≠ none →
          run.final (spot (turn + 1) (8 + (run.writes (turn + 1) : Int)) 0) = some head ∧ ∀ other, run.needs (spot (turn + 1) (8 + (run.writes (turn + 1) : Int)) 0) other → now.at other ≠ none := by
        intro now turn less some_ before
        refine ⟨writer_final some_ less, fun other need => ?_⟩
        rcases need with ⟨turn', _, _, _, at_, rfl⟩ | ⟨_, _, _, ⟨_, _, _, at_, _⟩ | ⟨_, _, at_, _, _, _⟩⟩
        · obtain ⟨rfl, _⟩ := spot_same (by omega) (by omega) (by omega) (by omega) at_; exact before
        all_goals have := (spot_same (by omega) (by omega) (by omega) (by omega) at_).2.2; omega
      cases is_ : what.puts with
      | none =>
        rw [is_] at member
        cases List.mem_singleton.mp member
        refine tracing_right question fun now going_ turn made x wide same seen => ?_
        have less := more made same
        obtain ⟨_, some_, to_, there⟩ := to_writer going_ (seen _ (.tail _ (.head _)))
        have writes := follows.writer turn less
        rw [← only made same, is_] at writes
        have writes : run.writes (turn + 1) = run.writes turn + 0 := writes
        have := carried 0 to_
        rw [← writes] at this
        rw [show ((0 : Int), (18 : Int)) = (((0 : Nat) : Int), 18) from rfl, this]
        refine right_ less some_ ?_
        rw [writes]; exact before_there follows going_ made some_ (by rw [there]; simp)
      | some put =>
        rw [is_] at member
        obtain ⟨letter, _, rfl⟩ := List.mem_map.mp member
        refine tracing_right question fun now going_ turn made x wide same seen => ?_
        have less := more made same
        obtain ⟨_, some_, to_, there⟩ := to_writer going_ (seen _ (.tail _ (.head _)))
        obtain ⟨before, _⟩ := up_ going_ to_ (seen _ (.tail _ (.tail _ (.head _))))
        have writes := follows.writer turn less
        rw [← only made same, is_] at writes
        have writes : run.writes (turn + 1) = run.writes turn + 1 := writes
        have := carried 1 to_
        rw [← writes] at this
        rw [show ((1 : Int), (18 : Int)) = (((1 : Nat) : Int), 18) from rfl, this]
        refine right_ less some_ ?_
        rw [writes, show (7 + ((run.writes turn + 1 : Nat) : Int)) = 8 + (run.writes turn : Int) by omega, before]; simp

theorem rules_right : ∀ step ∈ rules phases, step.StaysRight page run.final run.needs := by
  intro step member
  simp only [rules, working, List.mem_append] at member
  rcases member with ((member | member) | member) | member
  · obtain ⟨⟨name, what⟩, known, member⟩ := List.mem_flatMap.mp member
    exact (List.mem_append.mp member).elim (numberRules_right follows question known step) (textRules_right follows question known step)
  · exact goingOver_right follows question step member
  · exact comparing_right follows question step member
  · exact calculating_right follows question step member

end Right

/-- The rules for a calculation are enough for it. -/
theorem op_settles {run : Run} {turn : Nat} {op : Kind × Source × Source} {calculation : Calculation} (asked : Asked run.places (run.Finds turn) (some op) (some calculation)) :
    (∀ step ∈ opRules op, step ∈ calculating) ∧ Settles (opRules op) calculation.page calculation.final fun _ _ => False := by
  obtain ⟨kind, one, two⟩ := op
  obtain ⟨rfl, _, _, _, _, ⟨is_, _, _⟩, _⟩ := asked
  have easy : ∀ {place : Nat}, calculation.second = 1 * 10 ^ place → ∀ column, digitOf calculation.second column < 2 := fun {place} is_ column => by
    rw [is_]
    rcases Nat.lt_trichotomy column place with less | rfl | more
    · rw [digit_low _ less]; decide
    · rw [digit_at_place]; decide
    · obtain ⟨far, rfl⟩ : ∃ far, column = place + (far + 1) := ⟨column - place - 1, by omega⟩
      rw [digit_high, digit_beyond (by decide)]; decide
  have adds : calculation.kind = .adds → (∀ column, digitOf calculation.second column < 2) →
      (∀ step ∈ addingOne, step ∈ calculating) ∧ Settles addingOne calculation.page calculation.final fun _ _ => False := fun is_ low => by
    cases calculation <;> cases is_
    exact ⟨fun step member => kind_calculating .adds step (Adding.one_adds step member), Adding.settles_one _ low⟩
  unfold opRules
  split
  · rename_i same; simp only [Prod.mk.injEq] at same; obtain ⟨kind_, _, rfl⟩ := same; exact adds kind_ (easy (place := 0) (Option.some.inj is_).symm)
  · rename_i same; simp only [Prod.mk.injEq] at same; obtain ⟨kind_, _, rfl⟩ := same; exact adds kind_ (easy (Option.some.inj is_).symm)
  · rename_i same; cases same; exact ⟨kind_calculating _, calculation.alone⟩

/-! Something can always be done. -/

section Goes

include follows

/-- The marks from which a number is copied are on the finished page, and they come early. -/
theorem source_there {turn number : Nat} {x : Int} {source : Source} (made : turn ≤ run.last) (inside : run.Inside x) (finds : run.Finds turn source number) :
    ∃ looks, (looks, digitOf number (-1 - x).toNat) ∈ source.looks ∧ ∀ look ∈ looks, run.final (look.1.site (spot turn x 0)) = some look.2 ∧
      run.rank (look.1.site (spot turn x 0)) ≤ run.base turn + if source = .result then 4 * run.wide else run.wide := by
  obtain ⟨is_, ready, _⟩ := finds
  have small := digit_lt
  have row_ : ∀ {index : Nat}, index < 7 → 1 ≤ rowOf index ∧ rowOf index < 10 ∧ rowOf index ≠ 3 := fun few => by simp only [rowOf]; split <;> omega
  have reg_ : ∀ {index other : Nat} {far : Int}, index < 7 → run.Inside (x + far) → run.regs turn index = some other →
      run.final (spot turn (x + far) (rowOf index)) = some (digit (digitOf other (-1 - (x + far)).toNat)) ∧ run.rank (spot turn (x + far) (rowOf index)) ≤ run.base turn + run.wide := by
    intro index other far few inside is_
    have row := row_ few
    refine ⟨by rw [reg_at made (by omega) few, ite_eq_left inside, is_]; rfl, ?_⟩
    rw [rank_spot _ _ _ _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact Nat.le_refl _
  have line_ : ∀ {far : Int} (_ : x + far < 8 := by omega), run.rank (Place.site (spot turn x 0) (.top far 0)) ≤ run.base turn + run.wide := fun {far} near => by
    have : run.rank (x + far, 0) = 0 := run.rank_line _
    rw [top_site, Int.natCast_zero, this]; exact Nat.zero_le _
  have at_edge : ∀ {place : Nat}, (-1 - x).toNat = place → run.final (Place.site (spot turn x 0) (.top (place + 1) 0)) = some edge := fun {place} at_ => by
    rw [top_site, show x + ((place : Int) + 1) = 0 by omega]; exact line_edge
  have at_line : ∀ {place : Nat}, place < (-1 - x).toNat → run.final (Place.site (spot turn x 0) (.top (place + 1) 0)) = some line := fun {place} more => by
    rw [top_site]; exact line_inside (by omega)
  have below_ : ∀ {place : Nat}, (-1 - x).toNat < place → ([(Place.top (((-1 - x).toNat : Nat) + 1) 0, edge)], 0) ∈ Source.looks.below place ∧
      ∀ look ∈ [(Place.top (((-1 - x).toNat : Nat) + 1) 0, edge)], run.final (look.1.site (spot turn x 0)) = some look.2 ∧ run.rank (look.1.site (spot turn x 0)) ≤ run.base turn + run.wide :=
    fun less => ⟨List.mem_map.mpr ⟨_, List.mem_range.mpr less, rfl⟩, by simp only [List.mem_singleton, forall_eq]; exact ⟨at_edge rfl, line_⟩⟩
  cases source with
  | reg index =>
    refine ⟨_, List.mem_map.mpr ⟨_, List.mem_range.mpr (small number _), rfl⟩, ?_⟩
    simp only [List.mem_singleton, forall_eq, near_site, reduceCtorEq, ite_false]
    have := reg_ (far := 0) ready (by rwa [Int.add_zero]) is_
    rw [Int.add_zero] at this ⊢
    exact this
  | result =>
    refine ⟨_, List.mem_map.mpr ⟨_, List.mem_range.mpr (small number _), rfl⟩, ?_⟩
    simp only [List.mem_singleton, forall_eq, near_site, ite_true, Int.add_zero]
    obtain ⟨calculation, is', rfl⟩ := Option.map_eq_some_iff.mp is_
    have same := follows.places_same made is'
    have := calculation_at (site := (x, 3)) made is' same (by simp only; omega)
    rw [calculation.answer (by omega) (by omega), from_spot, Int.zero_add] at this
    refine ⟨this, ?_⟩
    rw [rank_spot _ _ _ _ (by omega) (by omega)]
    repeat rw [ite_eq_right (by omega)]
    exact Nat.le_refl _
  | form row =>
    refine ⟨_, List.mem_map.mpr ⟨_, List.mem_range.mpr (small number _), rfl⟩, ?_⟩
    simp only [List.mem_singleton, forall_eq, top_site, reduceCtorEq, ite_false, Int.add_zero]
    obtain ⟨belongs, few⟩ := form_at follows inside is_
    exact ⟨belongs, Nat.le_trans (run.rank_form few ready) (Nat.le_add_right _ _)⟩
  | tenfold index =>
    obtain ⟨other, is', rfl⟩ := Option.map_eq_some_iff.mp is_
    by_cases end_ : x = -1
    · subst end_
      rw [show digitOf (10 * other) (-1 - -1 : Int).toNat = 0 by simp [digitOf]]
      refine ⟨_, .head _, ?_⟩
      simp only [List.mem_singleton, forall_eq, reduceCtorEq, ite_false]
      exact ⟨line_edge, line_⟩
    · have place : (-1 - x).toNat = (-1 - (x + 1)).toNat + 1 := by omega
      rw [place, digit_tenfold]
      refine ⟨_, .tail _ (List.mem_map.mpr ⟨_, List.mem_range.mpr (small other _), rfl⟩), ?_⟩
      simp only [List.mem_singleton, forall_eq, near_site, reduceCtorEq, ite_false]
      exact reg_ ready (by omega) is'
  | tenth index =>
    obtain ⟨other, is', rfl⟩ := Option.map_eq_some_iff.mp is_
    by_cases end_ : x = -run.places
    · have : digitOf (other / 10) (-1 - x).toNat = 0 := by
        rw [digit_tenth, show (-1 - x).toNat + 1 = run.places by omega, digitOf, Nat.div_eq_of_lt (follows.regs_small made is')]
      rw [this]
      refine ⟨_, .head _, ?_⟩
      simp only [List.mem_singleton, forall_eq, reduceCtorEq, ite_false]
      refine ⟨?_, line_⟩
      rw [top_site, show x + -1 = -run.places - 1 by omega]; exact line_corner
    · have place : (-1 - (x + -1)).toNat = (-1 - x).toNat + 1 := by omega
      rw [digit_tenth, ← place]
      refine ⟨_, .tail _ (List.mem_map.mpr ⟨_, List.mem_range.mpr (small other _), rfl⟩), ?_⟩
      simp only [List.mem_singleton, forall_eq, near_site, reduceCtorEq, ite_false]
      exact reg_ ready (by omega) is'
  | fixed value =>
    have ready : value < 10 := ready
    have same_ : value = number := Option.some.inj is_
    rw [same_] at ready ⊢
    by_cases end_ : x = -1
    · subst end_
      rw [show (-1 - -1 : Int).toNat = 0 by omega, digit_first ready]
      refine ⟨_, .head _, ?_⟩
      simp only [List.mem_singleton, forall_eq, reduceCtorEq, ite_false]
      exact ⟨line_edge, line_⟩
    · have place : (-1 - x).toNat = (-1 - (x + 1)).toNat + 1 := by omega
      rw [place, digit_beyond ready]
      refine ⟨_, .tail _ (.head _), ?_⟩
      simp only [List.mem_singleton, forall_eq, reduceCtorEq, ite_false]
      exact ⟨line_inside (x := x + 1) (by omega), line_⟩
  | ones index =>
    obtain ⟨other, is', rfl⟩ := Option.map_eq_some_iff.mp is_
    by_cases end_ : x = -1
    · subst end_
      rw [show (-1 - -1 : Int).toNat = 0 by omega, digit_first (Nat.mod_lt _ (by decide)), ← digit_ones]
      refine ⟨_, .tail _ (List.mem_map.mpr ⟨_, List.mem_range.mpr (small other _), rfl⟩), ?_⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, reduceCtorEq, ite_false, near_site]
      exact ⟨⟨line_edge, line_⟩, reg_ (far := 0) ready inside is'⟩
    · have place : (-1 - x).toNat = (-1 - (x + 1)).toNat + 1 := by omega
      rw [place, digit_beyond (Nat.mod_lt _ (by decide))]
      refine ⟨_, .head _, ?_⟩
      simp only [List.mem_singleton, forall_eq, reduceCtorEq, ite_false]
      exact ⟨line_inside (x := x + 1) (by omega), line_⟩
  | worth place index =>
    obtain ⟨other, is', rfl⟩ := Option.map_eq_some_iff.mp is_
    rcases Nat.lt_trichotomy (-1 - x).toNat place with less | at_ | more
    · rw [digit_low _ less]; exact ⟨_, List.mem_append_left _ (below_ less).1, (below_ less).2⟩
    · rw [at_, digit_at_place, digit_first (digit_lt _ _), ← at_]
      refine ⟨_, List.mem_append_right _ (.tail _ (List.mem_map.mpr ⟨_, List.mem_range.mpr (small other _), rfl⟩)), ?_⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, reduceCtorEq, ite_false, near_site]
      exact ⟨⟨at_edge rfl, line_⟩, by simpa only [Int.add_zero] using reg_ (far := 0) ready (by rwa [Int.add_zero]) is'⟩
    · obtain ⟨far, is_⟩ : ∃ far, (-1 - x).toNat = place + (far + 1) := ⟨(-1 - x).toNat - place - 1, by omega⟩
      rw [is_, digit_high, digit_beyond (digit_lt _ _)]
      refine ⟨_, List.mem_append_right _ (.head _), ?_⟩
      simp only [List.mem_singleton, forall_eq, reduceCtorEq, ite_false]
      exact ⟨at_line more, line_⟩
  | above place index =>
    obtain ⟨other, is', rfl⟩ := Option.map_eq_some_iff.mp is_
    by_cases less : (-1 - x).toNat < place
    · rw [digit_low _ less]; exact ⟨_, List.mem_append_left _ (below_ less).1, (below_ less).2⟩
    · obtain ⟨far, at_⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt less)
      obtain ⟨end_, listed, there⟩ : ∃ end_ ∈ [edge, line], run.final (Place.site (spot turn x 0) (.top (place + 1) 0)) = some end_ := by
        by_cases zero : far = 0
        · exact ⟨_, .head _, at_edge (by omega)⟩
        · exact ⟨_, .tail _ (.head _), at_line (by omega)⟩
      rw [at_, digit_high, digit_from, ← at_]
      refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (small other _), List.mem_map.mpr ⟨_, listed, rfl⟩⟩), ?_⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, reduceCtorEq, ite_false, near_site]
      exact ⟨⟨there, line_⟩, by simpa only [Int.add_zero] using reg_ (far := 0) ready (by rwa [Int.add_zero]) is'⟩
  | power place =>
    cases is_
    rcases Nat.lt_trichotomy (-1 - x).toNat place with less | at_ | more
    · rw [digit_low _ less]; exact ⟨_, List.mem_append_left _ (below_ less).1, (below_ less).2⟩
    · rw [at_, digit_at_place]
      refine ⟨_, List.mem_append_right _ (.tail _ (.head _)), ?_⟩
      simp only [List.mem_singleton, forall_eq, reduceCtorEq, ite_false]
      exact ⟨at_edge at_, line_⟩
    · obtain ⟨far, is_⟩ : ∃ far, (-1 - x).toNat = place + (far + 1) := ⟨(-1 - x).toNat - place - 1, by omega⟩
      rw [is_, digit_high, digit_beyond (by decide)]
      refine ⟨_, List.mem_append_right _ (.head _), ?_⟩
      simp only [List.mem_singleton, forall_eq, reduceCtorEq, ite_false]
      exact ⟨at_line more, line_⟩

variable {now : Page Mark} (going_ : run.Going now.at) {all : List (Step Mark)}
include going_

/-- A number can be copied as soon as it is there. -/
theorem copy_goes {turn number bound : Nat} {x : Int} {source : Source} {target : Place} (known : ∀ step ∈ copy (run.name turn) source target, step ∈ all) (made : turn ≤ run.last)
    (inside : run.Inside x) (finds : run.Finds turn source number) (there : ∀ other mark, run.final other = some mark → run.rank other < bound → now.at other = some mark)
    (enough : run.base turn + (if source = .result then 4 * run.wide else run.wide) < bound) (good : ∀ far row, target = .top far row → run.Wide (x + far))
    (empty : now.at (target.site (spot turn x 0)) = none) : ∃ step ∈ all, step.acts ⟨now, []⟩ ≠ [] := by
  obtain ⟨looks, listed, seen⟩ := source_there follows made inside finds
  have wide_ : run.wide = run.places + 2 := rfl
  refine anchored_goes going_ (known _ (List.mem_map.mpr ⟨_, listed, rfl⟩)) (there _ _ (phase_at made (by omega)) ?_) (List.forall_mem_cons.mpr ⟨?_, fun look member => ?_⟩) good empty ?_
  · rw [rank_spot _ _ _ _ (by omega) (by omega), ite_eq_left rfl]
    split at enough <;> omega
  · refine there _ _ ?_ ?_
    · have := line_inside inside
      rw [top_site, Int.add_zero]; exact this
    · have := run.rank_line (x + 0) (by omega)
      rw [top_site, Int.natCast_zero, this]; omega
  · exact there _ _ (seen look member).1 (Nat.lt_of_le_of_lt (seen look member).2 enough)
  · refine List.forall_mem_cons.mpr ⟨fun far row same => by cases same; omega, fun look member far row same => ?_⟩
    rcases source_close listed look (.tail _ member) far row same with near | never
    · omega
    · have := near_of (seen look member).1 never
      rw [same] at this; exact this

omit follows in
/-- What is missing at the end can't be on the question. -/
theorem not_printed {site : Site} (belongs : run.final site ≠ none) (missing : now.at site = none) : ¬ run.Printed site := fun printed => by
  obtain ⟨mark, here⟩ := Option.ne_none_iff_exists'.mp belongs
  rw [is_there going_ printed here] at missing; cases missing

/-- What is missing in the text or its notes can be written as soon as everything before it is there. -/
theorem text_goes (has : ∀ step, Uses phases (run.text ≠ []) step → step ∈ all) {site : Site} {mark : Mark} (far : 8 ≤ site.1) (final_ : run.final site = some mark) (missing : now.at site = none)
    (there : ∀ other mark, run.final other = some mark → run.rank other < run.rank site → now.at other = some mark) : ∃ step ∈ all, step.acts ⟨now, []⟩ ≠ [] := by
  have new := not_printed going_ (by simp [final_]) missing
  have wide_ : run.wide = run.places + 2 := rfl
  have low : ∀ {turn : Nat} {x : Int}, 0 < (spot turn x 0).2 := fun {turn x} => by simp only [spot]; omega
  have edge_ : ∀ {turn : Nat}, (Place.top 0 0).path.mark now (spot turn 0 0) = some edge := fun {turn} =>
    (place_mark going_ low (fun far row same => by cases same; simp only [spot]; omega)).trans (is_there going_ (.inl ⟨rfl, by simp only [Place.site, spot]; omega⟩) line_edge)
  have some_text : run.text ≠ [] := by
    rcases side_some final_ far with ⟨_, _, is_, _⟩ | ⟨some_, _⟩
    · rintro none_; rw [none_] at is_; cases is_
    · exact some_
  have use : ∀ {turn : Nat}, turn ≤ run.last → ∀ {step}, step ∈ textRules (run.name turn) (run.what turn) → leads step = none → step ∈ all := fun made _ member none_ =>
    has _ (.text some_text (follows.known _ made) member fun _ same => by rw [none_] at same; cases same)
  have phase_there : ∀ {turn : Nat} {x : Int}, turn ≤ run.last → run.Wide x → run.base turn + (-x).toNat < run.rank site → now.at (spot turn x 0) = some (phase (run.name turn)) :=
    fun {turn x} made wide less => there _ _ (phase_at made wide) (by rw [rank_spot _ _ _ _ (by omega) (by omega), ite_eq_left rfl]; exact less)
  have writer_there : ∀ {turn : Nat}, turn ≤ run.last → run.text ≠ [] → run.base turn < run.rank site → now.at (spot turn (8 + run.writes turn) 0) = some head := fun {turn} made some_ less =>
    there _ _ (writer_final some_ made) (by rw [run.rank_note turn (8 + run.writes turn) 0 (by omega) (by omega) (by omega)]; exact less)
  have carry : ∀ {turn : Nat}, turn < run.last → ∀ {step}, step ∈ carryReader (run.name turn) (run.what turn).reads :: carryWriter (run.name turn) (run.what turn).puts → step ∈ all := by
    intro turn less step member
    refine use (Nat.le_of_lt less) (List.mem_append_right _ ?_) ?_
    rotate_left
    · rcases List.mem_cons.mp member with rfl | member
      · rfl
      · cases puts : (run.what turn).puts <;> rw [puts] at member
        · cases List.mem_singleton.mp member; rfl
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; rfl
    have goes := follows.goes turn less
    cases is_ : (run.what turn).goes <;> rw [is_] at goes <;> first | exact member | exact goes.elim
  have carried : ∀ {path : Path} {from_ : Site} {turn n : Nat} {row : Int} (far : Nat), path.to now from_ = spot turn (8 + (n : Int)) row →
      (path ++ walk (reach ((far : Int), 18)) ((far : Int), 18)).to now from_ = spot (turn + 1) (8 + ((n + far : Nat) : Int)) row := by
    intro path from_ turn n row far to_
    rw [to_append, to_, Path.to_far now (walk_far rfl)]; simp only [shift, spot, Prod.mk.injEq]; omega
  rcases side_some final_ far with ⟨zero, letter, is_, rfl⟩ | ⟨some_, rfl, turn, made, same | same⟩
  · obtain ⟨x, y⟩ := site
    simp only at zero far is_; subst zero
    obtain ⟨index, rfl⟩ : ∃ index : Nat, x = 8 + index := ⟨(x - 8).toNat, by omega⟩
    rw [show (8 + (index : Int) - 8).toNat = index by omega] at is_
    have some_ : run.text ≠ [] := by rintro none_; rw [none_] at is_; cases is_
    have late : ¬ index < run.writes 0 := fun less => new (.inr (.inr (.inr ⟨far, .inl ⟨rfl, by simp only; omega⟩⟩)))
    obtain ⟨made, at_, put⟩ := (follows.wrote index (List.getElem?_eq_some_iff.mp is_).1).resolve_left late
    have rank_ : run.rank (8 + (index : Int), 0) = run.base (run.wrote index) + 5 * run.wide := by
      rw [rank_text, ite_eq_right late]
    generalize run.wrote index = turn at *
    subst at_
    obtain ⟨put, puts⟩ := Option.isSome_iff_exists.mp put
    obtain ⟨_, letter', is', says⟩ := follows.puts turn made put puts
    cases is_.symm.trans is'
    have head_ := writer_there made some_ (by omega)
    have use : ∀ {step}, step ∈ put.rules (run.name turn) → step ∈ all := fun {step} member =>
      use made (List.mem_append_left _ (List.mem_append_left _ (by rw [puts]; exact member))) (by
        cases put with
        | letter one => cases List.mem_singleton.mp member; cases one <;> rfl
        | digit => obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; rfl)
    cases put with
    | letter one =>
      cases says
      obtain ⟨seen, _⟩ := writer_seen going_ (x := 0) (by omega) head_
      refine tracing_goes (use (.head _)) (phase_there (x := 0) made (by omega) (by omega)) ?_ (by rw [slot_to follows going_ seen]; exact missing)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨edge_, seen⟩
    | digit marker index =>
      obtain ⟨few, few', place, number, fits, marker_, number_, rfl⟩ := says
      obtain ⟨seen, _⟩ := writer_seen going_ (x := -1 - place) (by omega) head_
      have digit_ : ∀ {index number : Nat}, index < 7 → run.regs turn index = some number → (Place.near 0 (rowOf index)).path.mark now (spot turn (-1 - place) 0) = some (digit (digitOf number place)) := by
        intro index number few is_
        rw [place_mark (place := .near 0 (rowOf index)) going_ low nofun, near_site, Int.add_zero]
        refine there _ _ ?_ ?_
        · rw [reg_at made (by omega) few, ite_eq_left (by omega), is_, Option.bind_some, write, show (-1 - (-1 - (place : Int))).toNat = place by omega]
        · have row : 1 ≤ rowOf index ∧ rowOf index < 10 ∧ rowOf index ≠ 3 := by simp only [rowOf]; split <;> omega
          rw [rank_, rank_spot _ _ _ _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
      refine tracing_goes (use (List.mem_map.mpr ⟨_, List.mem_range.mpr (digit_lt number place), rfl⟩)) (phase_there (x := -1 - place) made (by omega) (by omega)) ?_ (by rw [slot_to follows going_ seen]; exact missing)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by rw [digit_ few marker_, marker_digit], digit_ few' number_, seen⟩
  all_goals
    subst same
    rcases turn with _ | turn
    · exact absurd (.inr (.inr (.inr ⟨far, by simp [spot]⟩))) new
    have rank_ : ∀ {x row : Int}, 0 ≤ row → row < 18 → 8 ≤ x → run.rank (spot (turn + 1) x row) = run.base (turn + 1) := fun one two far => run.rank_note _ _ _ one two far
    have more : run.base turn + 6 * run.wide ≤ run.base (turn + 1) := run.base_less (Nat.lt_succ_self turn)
  · have rank_ := rank_ (x := 8 + run.writes (turn + 1)) (row := 0) (by omega) (by omega) (by omega)
    have head_ := writer_there (turn := turn) (by omega) some_ (by omega)
    obtain ⟨seen, to_⟩ := writer_seen going_ (x := 0) (by omega) head_
    have writes := follows.writer turn made
    cases puts : (run.what turn).puts with
    | none =>
      rw [puts] at writes
      have writes : run.writes (turn + 1) = run.writes turn + 0 := writes
      have at_ := carried 0 to_
      rw [← writes] at at_
      refine tracing_goes (carry made (.tail _ (by rw [puts]; exact .head _))) (phase_there (x := 0) (by omega) (by omega) (by omega)) ?_ ((congrArg now.at at_).trans missing)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨edge_, seen⟩
    | some put =>
      rw [puts] at writes
      have writes : run.writes (turn + 1) = run.writes turn + 1 := writes
      have at_ := carried 1 to_
      rw [← writes] at at_
      obtain ⟨_, letter, is_, says⟩ := follows.puts turn (by omega) put puts
      have letter_ := there _ _ (text_final is_) (by rw [rank_]; exact text_rank follows (by omega) (List.getElem?_eq_some_iff.mp is_).1)
      have listed : letter ∈ put.letters := by
        cases put with
        | letter one => cases says; exact .head _
        | digit marker index => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := says; exact List.mem_map.mpr ⟨_, List.mem_range.mpr (digit_lt _ _), rfl⟩
      refine tracing_goes (carry made (.tail _ (by rw [puts]; exact List.mem_map.mpr ⟨_, listed, rfl⟩))) (phase_there (x := 0) (by omega) (by omega) (by omega)) ?_ ((congrArg now.at at_).trans missing)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨edge_, seen, ?_⟩
      rw [mark_append _ _ (List.cons_ne_nil _ _), to_, up_text going_ (by omega) (by rw [letter_]; simp)]; exact letter_
  · have rank_ := rank_ (x := 8 + run.reads (turn + 1)) (row := 4) (by omega) (by omega) (by omega)
    have head_ : now.at (spot turn (8 + run.reads turn) 4) = some head := there _ _ (reader_final some_ (by omega)) (by rw [rank_note _ _ _ _ (by omega) (by omega) (by omega)]; omega)
    obtain ⟨seen, to_⟩ := reader_seen going_ (x := 0) (by omega) head_
    have reads := follows.reads turn made
    have at_ := carried (if (run.what turn).reads then 1 else 0) to_
    rw [← reads] at at_
    have far_ : (if (run.what turn).reads then (1 : Int) else 0) = ((if (run.what turn).reads then 1 else 0 : Nat) : Int) := by split <;> rfl
    have known := carry made (.head _)
    rw [carryReader, far_] at known
    refine tracing_goes known (phase_there (x := 0) (by omega) (by omega) (by omega)) ?_ ((congrArg now.at at_).trans missing)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨edge_, seen⟩

/-- As long as something is missing and everything before it is there, some rule can go on. -/
theorem rules_goes (has : ∀ step, Uses phases (run.text ≠ []) step → step ∈ all) (first : ∀ index, run.regs 0 index = none) (site : Site) (belongs : run.final site ≠ none) (missing : now.at site = none)
    (before : ∀ other, run.rank other < run.rank site → run.final other ≠ none → now.at other ≠ none) : ∃ step ∈ all, step.acts ⟨now, []⟩ ≠ [] := by
  have there : ∀ other mark, run.final other = some mark → run.rank other < run.rank site → now.at other = some mark := fun other mark is_ less => by
    cases here : now.at other with
    | none => exact absurd here (before other less (by simp [is_]))
    | some mark' => exact (going_.right _ _ here).symm.trans is_
  have new := not_printed going_ belongs missing
  have wide_ : run.wide = run.places + 2 := rfl
  have begins := first
  have some_ := follows.some_
  have phase_there : ∀ {turn : Nat} {x : Int}, turn ≤ run.last → run.Wide x → run.base turn + (-x).toNat < run.rank site → now.at (spot turn x 0) = some (phase (run.name turn)) :=
    fun {turn x} made wide less => there _ _ (phase_at made wide) (by rw [rank_spot _ _ _ _ (by omega) (by omega), ite_eq_left rfl]; exact less)
  have line_there : ∀ {x : Int} {mark : Mark}, run.final (x, 0) = some mark → (Outside mark) → now.at (x, 0) = some mark := fun {x mark} is_ never => is_there going_ (.inl ⟨rfl, (final_some is_ (near_of is_ never)).1⟩) is_
  have edge_ : ∀ {turn : Nat}, now.at (Place.site (spot turn 0 0) (.top 0 0)) = some edge := fun {_} => line_there line_edge no_letter
  have known : ∀ {turn : Nat}, turn ≤ run.last → ∀ step ∈ numberRules (run.name turn) (run.what turn), leads step = none → step ∈ all := fun {turn} made step member none_ =>
    has _ (.phase (follows.known turn made) member fun _ same => by rw [none_] at same; cases same)
  have onward : ∀ {turn turn' : Nat}, turn ≤ run.last → turn' ≤ run.last → ∀ step ∈ numberRules (run.name turn) (run.what turn), leads step = some (run.name turn') → step ∈ all := fun {turn turn'} made made' step member next =>
    has _ (.phase (follows.known turn made) member fun _ same => by rw [next] at same; cases same; exact ⟨_, follows.known turn' made'⟩)
  obtain ⟨mark, final_⟩ := Option.ne_none_iff_exists'.mp belongs
  by_cases far : 8 ≤ site.1
  · exact text_goes follows going_ has far final_ missing there
  obtain ⟨wide, ⟨row, few, at_, here⟩ | ⟨turn, row, made, at_, low, high, here⟩⟩ := final_some final_ (by omega)
  · obtain ⟨x, y⟩ := site
    simp only at at_ here wide
    subst at_
    have late : 0 < row → ¬ run.given row → run.rank (x, (row : Int)) = run.base (run.when row) + 5 * run.wide := fun pos free => by
      unfold rank; simp only [Int.toNat_natCast]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by rintro (_ | _) <;> first | omega | contradiction)]
    rcases top_cases here with ⟨rfl, _⟩ | ⟨pos, inside, ⟨number, is_, _⟩ | ⟨_, place, value, is_, is__, _⟩⟩
    · exact absurd (.inl ⟨rfl, wide⟩) new
    · have free : ¬ run.given row := fun given => new (.inr (.inl ⟨by simp only; omega, by simp only; omega, by simp only; omega, given⟩))
      obtain ⟨_, _, given | ⟨made, source, member⟩⟩ := follows.written row (by simp [is_])
      · exact absurd given free
      obtain ⟨_, _, _, _, is', finds⟩ := follows.writes _ made row source member
      cases is_.symm.trans is'
      refine copy_goes follows going_ (target := .top 0 row) (fun step inside_ => known made step ?_ (copy_leads step inside_)) made inside finds there ?_ ?_ (by rw [top_site, Int.add_zero]; exact missing)
      · simp only [numberRules, List.mem_append]; exact .inl (.inr (List.mem_flatMap.mpr ⟨_, member, inside_⟩))
      · rw [late pos free]; split <;> omega
      · intro far row same; cases same; omega
    · have free : ¬ run.given row := fun given => new (.inr (.inl ⟨by simp only; omega, by simp only; omega, by simp only; omega, given⟩))
      obtain ⟨_, _, none_, _, given | ⟨made, member⟩⟩ := follows.said row _ is_
      · exact absurd given free
      subst is__
      refine anchored_goes going_ (x := 0) (target := .top (-1 - place) row) (known made _ (by simp only [numberRules, List.mem_append]; exact .inr (List.mem_map.mpr ⟨_, member, rfl⟩)) rfl)
        (phase_there made (by omega) (by rw [late pos free]; omega)) (List.forall_mem_singleton.mpr edge_) ?_ (by rw [top_site, Int.zero_add]; exact missing)
      intro far row same; cases same; omega
  · obtain ⟨x, y⟩ := site
    simp only at at_ here wide
    rw [at_] at missing new there phase_there
    clear at_ belongs before final_
    rcases frame_cases low high here with ⟨rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨index, few, rfl, inside, number, is_, _⟩ | ⟨rfl, inside, first, second, one, two, _⟩ | ⟨rfl, right_, is_, _⟩ | ⟨low, high, calculation, is_, here⟩
    · by_cases right_ : x = 0
      · subst right_
        cases turn with
        | zero => exact absurd (.inr (.inr (.inl rfl))) new
        | succ turn =>
          have less : turn < run.last := by omega
          have goes := follows.goes turn less
          have rank_ : run.rank (spot (turn + 1) 0 0) = run.base (turn + 1) := by rw [rank_spot _ _ _ _ (by omega) (by omega), ite_eq_left rfl]; rfl
          have more : run.base turn + 6 * run.wide ≤ run.base (turn + 1) := run.base_less (Nat.lt_succ_self turn)
          have use : ∀ {step}, step ∈ goOn (run.name turn) (run.what turn).goes → leads step = some (run.name (turn + 1)) → step ∈ all := fun member =>
            onward (turn := turn) (turn' := turn + 1) (by omega) (by omega) _ (by simp only [numberRules, List.mem_append]; exact .inl (.inl (.inl (.inr member))))
          have missing' : now.at (Place.site (spot turn 0 0) (.near 0 18)) = none := by
            rw [near_site, show (18 : Int) = 18 + 0 from rfl, next_spot]; exact missing
          cases is_ : (run.what turn).goes with
          | stop => rw [is_] at goes; exact goes.elim
          | on next =>
            rw [is_] at use goes
            exact anchored_goes going_ (use (List.mem_singleton.mpr rfl) (congrArg some goes.symm)) (phase_there (by omega) (by omega) (by omega)) (List.forall_mem_singleton.mpr edge_) nofun missing'
          | compared next =>
            rw [is_] at use goes
            obtain ⟨first, second, one, two, next_⟩ := goes
            refine anchored_goes going_ (use (List.mem_map.mpr ⟨compare first second, by cases compare first second <;> simp, rfl⟩) (congrArg some next_.symm)) (phase_there (by omega) (by omega) (by omega))
              (List.forall_mem_cons.mpr ⟨edge_, List.forall_mem_singleton.mpr ?_⟩) nofun missing'
            rw [near_site]
            refine there _ _ ((noted_at (by omega) (by omega) one two).trans (by simp)) ?_
            rw [rank_, rank_spot _ _ _ _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
          | seen row value table =>
            rw [is_] at use goes
            obtain ⟨few, ready, once, place, there', goes⟩ := goes
            obtain ⟨some_, _, none_, fits, _⟩ := follows.said row _ there'
            simp only at fits
            refine anchored_goes going_ (use (List.mem_map.mpr ⟨_, goes, rfl⟩) rfl) (phase_there (by omega) (by omega) (by omega))
              (List.forall_mem_cons.mpr ⟨edge_, List.forall_mem_singleton.mpr ?_⟩) nofun missing'
            rw [top_site]
            refine there _ _ ?_ ?_
            · rw [final_top (by omega) few, top, ite_eq_right (by omega), ite_eq_left (by omega), none_, there', Option.bind_some, ite_eq_left (by simp only; omega)]
            · have := run.rank_form (x := 0 + (-1 - place)) few ready
              rw [rank_]; omega
          | read table =>
            rw [is_] at goes
            obtain ⟨before, _, letter, is', goes⟩ := goes
            have some' : run.text ≠ [] := by rintro none_; rw [none_] at is'; cases is'
            have head_ : now.at (spot turn (8 + run.reads turn) 4) = some head := there _ _ (reader_final some' (by omega)) (by rw [rank_, rank_note _ _ _ _ (by omega) (by omega) (by omega)]; omega)
            have letter_ := there _ _ (text_final is') (by
              rw [rank_]; exact text_rank follows (Nat.lt_of_lt_of_le before (writes_more follows (Nat.le_succ turn) made)) (List.getElem?_eq_some_iff.mp is').1)
            obtain ⟨seen, to_⟩ := reader_seen going_ (x := 0) (by omega) head_
            refine tracing_goes (has _ (.text some' (follows.known turn (by omega)) (List.mem_append_left _ (List.mem_append_right _
              (by rw [is_]; exact List.mem_map.mpr ⟨_, goes, rfl⟩))) fun _ same => by cases same; exact ⟨_, follows.known (turn + 1) (by omega)⟩)) (phase_there (by omega) (by omega) (by omega)) ?_ (by rw [place_to (place := .near 0 18) going_ (by simp only [spot]; omega) nofun]; exact missing')
            simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
            exact ⟨(place_mark going_ (by simp only [spot]; omega) (fun far row same => by cases same; simp only [spot]; omega)).trans edge_, seen, by
              rw [mark_append _ _ (List.cons_ne_nil _ _), to_, up_text going_ (by omega) (by rw [letter_]; simp)]; exact letter_⟩
          | back index table place =>
            rw [is_] at use goes
            obtain ⟨few, inside, once, number, there', goes⟩ := goes
            refine anchored_goes going_ (use (List.mem_map.mpr ⟨_, goes, rfl⟩) rfl) (phase_there (by omega) (by omega) (by omega))
              (List.forall_mem_cons.mpr ⟨edge_, List.forall_mem_singleton.mpr ?_⟩) nofun missing'
            have low : 1 ≤ rowOf index ∧ rowOf index < 10 ∧ rowOf index ≠ 3 := by simp only [rowOf]; split <;> omega
            rw [near_site]
            refine there _ _ ?_ ?_
            · rw [reg_at (by omega) (by omega) few, ite_eq_left (by omega), there', Option.bind_some, write, show (-1 - ((0 : Int) + (-1 - place))).toNat = place by omega]
            · rw [rank_, rank_spot _ _ _ _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
      · have use : ∀ {step}, step ∈ begin_ (run.name turn) → leads step = some (run.name turn) → step ∈ all := fun member =>
          onward made made _ (by simp only [numberRules, List.mem_append]; exact .inl (.inl (.inl (.inl (.inl member)))))
        have here := phase_there made (x := x + 1) (by omega) (by rw [rank_spot _ _ _ _ (by omega) (by omega), ite_eq_left rfl]; omega)
        have missing' : now.at (Place.site (spot turn (x + 1) 0) (.near (-1) 0)) = none := by rw [near_site, show x + 1 + -1 = x by omega]; exact missing
        by_cases left_ : x = -run.places - 1
        · refine anchored_goes going_ (use (.tail _ (.head _)) rfl) here (List.forall_mem_singleton.mpr ?_) nofun missing'
          rw [top_site, show x + 1 + -1 = -run.places - 1 by omega]; exact line_there line_corner no_letter
        · refine anchored_goes going_ (use (.head _) rfl) here (List.forall_mem_singleton.mpr ?_) nofun missing'
          rw [top_site, show x + 1 + -1 = x by omega]; exact line_there (line_inside (by omega)) no_letter
    · refine anchored_goes going_ (target := .near 0 3) (known made _ (by simp only [numberRules, List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (.tail _ (.tail _ (.head _)))))))) rfl)
        (phase_there made wide ?_) (List.forall_mem_singleton.mpr ?_) nofun (by rw [near_site, Int.add_zero]; exact missing)
      · rw [rank_spot _ _ _ _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
      · rw [top_site, Int.add_zero]; exact line_there line_corner no_letter
    · cases turn with
      | zero => rw [first] at is_; cases is_
      | succ turn =>
        obtain ⟨source, member⟩ := follows.from_ turn (by omega) index number is_
        obtain ⟨_, _, is', finds⟩ := follows.next turn (by omega) index source member
        cases is_.symm.trans is'
        refine copy_goes follows going_ (target := .near 0 (18 + rowOf index)) (fun step inside_ => known (turn := turn) (by omega) step ?_ (copy_leads step inside_)) (by omega) inside finds there ?_ nofun
          (by rw [near_site, next_spot, Int.add_zero]; exact missing)
        · simp only [numberRules, List.mem_append]; exact .inl (.inl (.inr (List.mem_flatMap.mpr ⟨_, member, inside_⟩)))
        · have more : run.base turn + 6 * run.wide ≤ run.base (turn + 1) := run.base_less (Nat.lt_succ_self turn)
          rw [rank_spot _ _ _ _ low high]; split <;> omega
    · have rank_ : run.rank (spot turn x 3) = run.base turn + (2 * run.wide + (x + run.places + 1).toNat) := by
        rw [rank_spot _ _ _ _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      have second_there := two
      have number_ : ∀ {index number : Nat} {x' : Int}, index < 2 → run.Inside x' → run.regs turn index = some number →
          now.at (spot turn x' (rowOf index)) = some (digit (digitOf number (-1 - x').toNat)) := by
        intro index number x' few inside is_
        refine there _ _ (by rw [reg_at made (by omega) (by omega), ite_eq_left inside, is_]; rfl) ?_
        rw [rank_, rank_spot _ _ _ _ (by simp only [rowOf]; split <;> omega) (by simp only [rowOf]; split <;> omega), ite_eq_right (by simp only [rowOf]; split <;> omega),
          ite_eq_right (by simp only [rowOf]; split <;> omega), ite_eq_left (by simp only [rowOf]; split <;> omega)]
        omega
      have one := number_ (by omega) inside one
      have two := number_ (by omega) inside two
      have use : ∀ {step}, step ∈ comparing → step ∈ all := fun member => by
        cases turn with
        | zero => rw [begins] at second_there; cases second_there
        | succ turn =>
          obtain ⟨source, there⟩ := follows.from_ turn (by omega) 1 _ second_there
          exact has _ (.compares (follows.known turn (by omega)) there member)
      have before : ∃ which, now.at (spot turn (x - 1) 3) = some (noted which) ∧ which = compare (first / 10 ^ (-1 - (x - 1)).toNat) (second / 10 ^ (-1 - (x - 1)).toNat) := by
        have enough : run.rank (spot turn (x - 1) 3) < run.rank (spot turn x 3) := by
          rw [rank_, rank_spot _ _ _ _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
        by_cases left_ : x = -run.places
        · refine ⟨.eq, there _ _ (by rw [left_]; exact front_at made) enough, ?_⟩
          rw [show (-1 - (x - 1)).toNat = run.places by omega, Nat.div_eq_of_lt (follows.regs_small made (by assumption)), Nat.div_eq_of_lt (follows.regs_small made (by assumption))]; rfl
        · exact ⟨_, there _ _ (noted_at made (by omega) (by assumption) (by assumption)) enough, rfl⟩
      obtain ⟨which, before, is_⟩ := before
      have missing' : now.at (shift (spot turn (x - 1) 3) (1, 0)) = none := by rw [from_spot, Int.sub_add_cancel]; exact missing
      by_cases same : which = .eq
      · subst same
        refine ⟨_, use (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (digit_lt first (-1 - x).toNat), List.mem_map.mpr ⟨_, List.mem_range.mpr (digit_lt second (-1 - x).toNat), rfl⟩⟩)),
          List.ne_nil_of_mem ((see_acts ⟨_, .head _⟩).mpr ⟨spot turn (x - 1) 3, ?_, missing', rfl⟩)⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero, from_spot, Int.sub_add_cancel]
        exact ⟨before, one, two⟩
      · refine ⟨_, use (List.mem_append_right _ (List.mem_flatMap.mpr ⟨which, by cases which <;> simp at same ⊢, List.mem_map.mpr ⟨_, List.mem_range.mpr (digit_lt first (-1 - x).toNat), rfl⟩⟩)),
          List.ne_nil_of_mem ((see_acts ⟨_, .head _⟩).mpr ⟨spot turn (x - 1) 3, ?_, missing', rfl⟩)⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero, from_spot, Int.sub_add_cancel]
        exact ⟨before, one⟩
    all_goals
      have op := follows.op turn made
      obtain ⟨calculation, is'⟩ : ∃ calculation, run.calculation turn = some calculation := by first | exact Option.isSome_iff_exists.mp is_ | exact ⟨_, is_⟩
      rw [is'] at op
      obtain ⟨⟨kind, one, two⟩, what⟩ : ∃ all, (run.what turn).op = some all := by
        cases what : (run.what turn).op with
        | none => rw [what] at op; exact op.elim
        | some all => exact ⟨all, rfl⟩
      rw [what] at op
      obtain ⟨signs, places_, noOne, noTwo, one_, two_, fits_⟩ := op
      have use : ∀ {step}, step ∈ setUp (run.name turn) (some (kind, one, two)) → leads step = none → step ∈ all := fun member =>
        known made _ (by simp only [numberRules, List.mem_append, what]; exact .inl (.inl (.inl (.inl (.inr member)))))
      have number_ : ∀ {x' row' : Int}, run.Inside x' → row' = 13 ∨ row' = 14 → run.rank (spot turn x' row') = run.base turn + (run.wide + 1) := fun inside or_ => by
        rw [rank_spot _ _ _ _ (by omega) (by omega)]
        repeat rw [ite_eq_right (by omega)]
        exact congrArg _ (ite_eq_left ⟨inside, or_⟩)
      have first_ : ∀ {x' : Int}, run.Inside x' → run.final (spot turn x' 13) = some (digit (digitOf calculation.first (-1 - x').toNat)) := fun {x'} inside => by
        have := calculation_at (site := (x', 0)) made is' places_ (by simp only; omega)
        rw [calculation.first_at (by omega) (by omega), from_spot, Int.zero_add] at this; exact this
      have second_ : ∀ {x' : Int}, run.Inside x' → run.final (spot turn x' 14) = some (digit (digitOf calculation.second (-1 - x').toNat)) := fun {x'} inside => by
        have := calculation_at (site := (x', 1)) made is' places_ (by simp only; omega)
        rw [calculation.second_at (by omega) (by omega), from_spot, Int.zero_add] at this; exact this
    · have rank_ : run.rank (spot turn x 17) = run.base turn + (2 * run.wide + (x + run.places + 1).toNat) := by
        rw [rank_spot _ _ _ _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      by_cases left_ : x = -run.places - 1
      · refine anchored_goes going_ (use (.head _) rfl) (phase_there made wide (by omega)) (List.forall_mem_singleton.mpr ?_) nofun (by rw [near_site, Int.add_zero]; exact missing)
        rw [top_site, Int.add_zero, left_]; exact line_there line_corner no_letter
      · have inside : run.Inside x := by omega
        refine ⟨_, ?_, List.ne_nil_of_mem ((see_acts (sees := [((0, 0), some ready), ((1, -4), some (digit (digitOf calculation.first (-1 - x).toNat))), ((1, -3), some (digit (digitOf calculation.second (-1 - x).toNat)))])
          (target := (1, 0)) (mark := ready) ⟨_, .head _⟩).mpr ⟨spot turn (x - 1) 17, ?_, ?_, rfl⟩)⟩
        · exact has _ (.goes_over (follows.known turn made) (by simp [what]) (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (digit_lt _ _), List.mem_map.mpr ⟨_, List.mem_range.mpr (digit_lt _ _), rfl⟩⟩))
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, shift_zero, from_spot, Int.sub_add_cancel]
          refine ⟨there _ _ (ready_at made (by simp [is']) (by omega) (by omega)) ?_, there _ _ (first_ inside) ?_, there _ _ (second_ inside) ?_⟩
          · rw [rank_, rank_spot _ _ _ _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
          · rw [rank_]; exact Nat.lt_of_le_of_lt (Nat.le_of_eq (number_ inside (.inl rfl))) (by omega)
          · rw [rank_]; exact Nat.lt_of_le_of_lt (Nat.le_of_eq (number_ inside (.inr rfl))) (by omega)
        · rw [from_spot, Int.sub_add_cancel]; exact missing
    · by_cases number : run.Inside x ∧ (row = 13 ∨ row = 14)
      · obtain ⟨inside, at_⟩ := number
        have rank_ := number_ inside at_
        rcases at_ with rfl | rfl
        · refine copy_goes follows going_ (target := .near 0 13) (fun step member => use (.tail _ (.tail _ (List.mem_append_left _ member))) (copy_leads step member)) made inside one_ there ?_ nofun
            (by rw [near_site, Int.add_zero]; exact missing)
          rw [rank_, ite_eq_right noOne]; omega
        · refine copy_goes follows going_ (target := .near 0 14) (fun step member => use (.tail _ (.tail _ (List.mem_append_right _ member))) (copy_leads step member)) made inside two_ there ?_ nofun
            (by rw [near_site, Int.add_zero]; exact missing)
          rw [rank_, ite_eq_right noTwo]; omega
      · by_cases sign : x = 0 ∧ row = 13
        · obtain ⟨rfl, rfl⟩ := sign
          have rank_ : run.rank (spot turn 0 13) = run.base turn + 3 * run.wide := by
            rw [rank_spot _ _ _ _ (by omega) (by omega)]
            repeat rw [ite_eq_right (by omega)]
            exact congrArg _ (ite_eq_left ⟨rfl, rfl⟩)
          refine anchored_goes going_ (use (.tail _ (.head _)) (by cases kind <;> rfl)) (phase_there made wide (by omega)) (List.forall_mem_cons.mpr ⟨edge_, List.forall_mem_singleton.mpr ?_⟩) nofun
            (by rw [near_site]; exact missing)
          rw [near_site]
          refine there _ _ (ready_at made (by simp [is']) (by omega) (by omega)) ?_
          rw [rank_, rank_spot _ _ _ _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
        · have rank_ : run.rank (spot turn x row) = run.base turn + 4 * run.wide := by
            rw [rank_spot _ _ _ _ (by omega) (by omega)]
            repeat rw [ite_eq_right (by omega)]
          have at_ : shift (spot turn 0 13) (x, row - 13) = spot turn x row := by rw [from_spot, Int.zero_add, show 13 + (row - 13) = row by omega]
          cases is_.symm.trans is'
          have page_ : ∀ site, calculation.page.at site ≠ none → now.at (shift (spot turn 0 13) site) ≠ none := by
            intro site page_
            obtain ⟨x', y'⟩ := site
            rw [from_spot, Int.zero_add]
            rcases calculation.page_there page_ with ⟨rfl, rfl⟩ | ⟨left_, right_, rfl | rfl⟩
            · have := calculation_at (site := (0, 0)) made is_ places_ (by simp only; omega)
              rw [calculation.sign_at, from_spot] at this
              refine fun none_ => absurd ((there _ _ this ?_).symm.trans none_) (by simp)
              rw [rank_, rank_spot _ _ _ _ (by omega) (by omega)]
              repeat rw [ite_eq_right (by omega)]
              rw [ite_eq_left (by omega)]; omega
            · exact fun none_ => absurd ((there _ _ (first_ (by omega)) (by rw [rank_]; exact Nat.lt_of_le_of_lt (Nat.le_of_eq (number_ (by omega) (.inl rfl))) (by omega))).symm.trans none_) (by simp)
            · exact fun none_ => absurd ((there _ _ (second_ (by omega)) (by rw [rank_]; exact Nat.lt_of_le_of_lt (Nat.le_of_eq (number_ (by omega) (.inr rfl))) (by omega))).symm.trans none_) (by simp)
          obtain ⟨known, enough⟩ := op_settles (op := (kind, one, two)) ⟨signs, places_, noOne, noTwo, one_, two_, fits_⟩
          obtain ⟨step, member, can⟩ := (calculation.with_ known enough).goes (fun _ inside => calculation_at made is_ (follows.places_same made is_) inside) going_.right (site := (x, row - 13)) page_
            (by rw [show (calculation.with_ known enough).final = calculation.final from rfl, here]; simp) ((congrArg now.at at_).trans missing)
          exact ⟨step, has _ (.calculates (follows.known turn made) what member), can⟩

end Goes

/-- The whole work can be done with the rules that it uses, whatever its phases are. It doesn't matter which other rules for phases are known. -/
theorem settles {page : Page Mark} {phases' : List (Nat × Phase)} {all : List (Step Mark)} (follows : run.Follows phases) (follows' : run.Follows phases') (has : ∀ step, Uses phases (run.text ≠ []) step → step ∈ all)
    (only : ∀ step ∈ all, step ∈ rules phases') (first : ∀ index, run.regs 0 index = none) (question : page.at = run.shown) : Settles all page run.final run.needs := by
  refine .of_least run.rank ?_ ?_ (fun step member => rules_right follows' question step (only step member)) fun now partway site belongs missing before => ?_
  · intro site mark here
    rw [question] at here
    unfold shown at here; split at here
    · exact here
    · cases here
  · refine ⟨((List.range (run.places + 2)).flatMap fun (x : Nat) => (List.range (34 + 18 * run.last)).map fun (y : Nat) => (-(x : Int), (y : Int))) ++
      (List.range run.text.length).map (fun index : Nat => ((8 + (index : Int), 0) : Site)) ++ (List.range (run.last + 1)).flatMap (fun turn => [spot turn (8 + run.writes turn) 0, spot turn (8 + run.reads turn) 4]), fun ⟨x, y⟩ there => ?_⟩
    obtain ⟨mark, here⟩ := Option.ne_none_iff_exists'.mp there
    by_cases far : 8 ≤ x
    · rcases side_some here far with ⟨zero, letter, is_, _⟩ | ⟨_, _, turn, made, same⟩
      · refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(x - 8).toNat, List.mem_range.mpr (List.getElem?_eq_some_iff.mp is_).1, ?_⟩))
        simp only at zero; subst zero; simp only [Prod.mk.injEq, and_true]; omega
      · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨turn, List.mem_range.mpr (by omega), ?_⟩)
        rcases same with same | same <;> rw [same] <;> simp
    have : run.Wide x ∧ 0 ≤ y ∧ y < 34 + 18 * run.last := by
      obtain ⟨wide, ⟨row, few, at_, _⟩ | ⟨turn, row, made, at_, low, high, _⟩⟩ := final_some here (by simp only; omega)
      · simp only at wide at_; omega
      · simp only [spot, Prod.mk.injEq] at wide at_; omega
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(-x).toNat, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨y.toNat, List.mem_range.mpr (by omega), Prod.ext ?_ ?_⟩⟩)) <;> simp only <;> omega
  · rw [question] at partway
    exact rules_goes follows partway has first site belongs missing before

end Run

end Ink.Ledger
