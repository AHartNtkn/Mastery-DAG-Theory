import InkObservation

/-! A four-tick binary target submission has only one transition. -/

set_option autoImplicit false

namespace Ink.Control

variable {limits : Limits}

/-- The two operands vary independently at fixed relative sites. The base board
supplies the cursor and every other cell except for the fresh target. -/
structure BinaryTarget (limits : Limits) where
  first : Offset limits
  second : Offset limits
  target : Offset limits
  distinct : [first.val, second.val, target.val].Nodup
  base : Board limits
  result : Glyph limits → Glyph limits → Glyph limits
  variesFirst : ∀ x y, ∃ other, result x y ≠ result other y
  variesSecond : ∀ x y, ∃ other, result x y ≠ result x other

namespace BinaryTarget

variable (problem : BinaryTarget limits)

def input (x y : Glyph limits) : Board limits :=
  { problem.base with ink := fun site =>
      if site = Ink.shift problem.base.pos problem.first.val then some x
      else if site = Ink.shift problem.base.pos problem.second.val then some y
      else if site = Ink.shift problem.base.pos problem.target.val then none
      else problem.base.ink site }

def Correct (x y : Glyph limits) (output : Board limits) : Prop :=
  output.pos = problem.base.pos ∧
  sample output problem.target = some (problem.result x y) ∧
  ∀ site, site ≠ Ink.shift problem.base.pos problem.target.val →
    output.ink site = (problem.input x y).ink site

def Solves (memory : Memory limits) : Prop :=
  ∀ x y trace output, Submitted memory (problem.input x y) trace output →
    problem.Correct x y output

private theorem shift_eq (origin a b : Site) : Ink.shift origin a = Ink.shift origin b ↔ a = b := by
  simp [Ink.shift, Prod.ext_iff]

private theorem fresh (x y : Glyph limits) :
    sample (problem.input x y) problem.target = none := by
  have first : problem.target.val ≠ problem.first.val :=
    fun equal => (List.nodup_cons.mp problem.distinct).1 (by simp [equal])
  have second : problem.target.val ≠ problem.second.val :=
    fun equal => (List.nodup_cons.mp (List.nodup_cons.mp problem.distinct).2).1 (by simp [equal])
  simp [input, sample, shift_eq, first, second]

private theorem replay_operand {memory : Memory limits} (solves : problem.Solves memory)
    {x y x' y' : Glyph limits} {trace : Trace} {output : Board limits} {sites : List Site}
    (correct : problem.Correct x y output)
    (replay : ∀ other : Board limits,
      (∀ site ∈ sites, (problem.input x y).ink (Ink.shift (problem.input x y).pos site) =
        other.ink (Ink.shift other.pos site)) →
      ∃ replayed, Submitted memory other trace replayed ∧
        (∀ site, output.pos = Ink.shift (problem.input x y).pos site → replayed.pos = Ink.shift other.pos site) ∧
        (∀ site, (problem.input x y).ink (Ink.shift (problem.input x y).pos site) =
          other.ink (Ink.shift other.pos site) →
          output.ink (Ink.shift (problem.input x y).pos site) = replayed.ink (Ink.shift other.pos site)))
    (agree : ∀ site ∈ sites, (problem.input x y).ink (Ink.shift problem.base.pos site) =
      (problem.input x' y').ink (Ink.shift problem.base.pos site)) :
    problem.result x y = problem.result x' y' := by
  obtain ⟨replayed, submitted, _, preserved⟩ := replay (problem.input x' y') agree
  have accepted := solves x' y' trace replayed submitted
  have equal := preserved problem.target.val (by
    change sample (problem.input x y) problem.target = sample (problem.input x' y') problem.target
    simp only [problem.fresh])
  change output.ink (Ink.shift problem.base.pos problem.target.val) =
    replayed.ink (Ink.shift problem.base.pos problem.target.val) at equal
  have first := correct.2.1
  have second := accepted.2.1
  unfold sample at first second
  rw [correct.1] at first
  rw [accepted.1] at second
  exact Option.some.inj (first.symm.trans (equal.trans second))

/-- Replaying a submission must read both operands. The fresh target adds one
further observation, and each successful transition reserves a physical tick. -/
theorem fast_trace_singleton {memory : Memory limits} (solves : problem.Solves memory)
    {x y : Glyph limits} {trace : Trace} {output : Board limits}
    (submitted : Submitted memory (problem.input x y) trace output)
    (fast : (trace.map Interval.ticks).sum ≤ 4) :
    ∃ interval, trace = [interval] := by
  obtain ⟨sites, budget, unchanged, replay⟩ := submitted.replay_budget
  have correct := solves x y trace output submitted
  have targetPresent : problem.target.val ∈ sites := by
    apply Classical.byContradiction
    intro absent
    have equal := unchanged _ absent
    change output.ink (Ink.shift problem.base.pos problem.target.val) = sample (problem.input x y) problem.target at equal
    rw [problem.fresh, ← correct.1] at equal
    change sample output problem.target = none at equal
    rw [correct.2.1] at equal
    contradiction
  have firstPresent : problem.first.val ∈ sites := by
    apply Classical.byContradiction
    intro absent
    obtain ⟨x', different⟩ := problem.variesFirst x y
    apply different (problem.replay_operand solves correct replay ?_)
    intro site present
    have outside : site ≠ problem.first.val := fun equal => absent (equal ▸ present)
    simp [input, shift_eq, outside]
  have secondPresent : problem.second.val ∈ sites := by
    apply Classical.byContradiction
    intro absent
    obtain ⟨y', different⟩ := problem.variesSecond x y
    apply different (problem.replay_operand solves correct replay ?_)
    intro site present
    have outside : site ≠ problem.second.val := fun equal => absent (equal ▸ present)
    simp [input, shift_eq, outside]
  have three : 3 ≤ sites.length := by
    apply problem.distinct.length_le_of_subset
    intro site present
    simp only [List.mem_cons, List.mem_singleton] at present
    rcases present with rfl | rfl | rfl
    · exact firstPresent
    · exact secondPresent
    · exact targetPresent
  cases trace with
  | nil => simp at budget; omega
  | cons head tail =>
    have empty : tail.length = 0 := by simp at budget; omega
    exact ⟨head, by rw [List.length_eq_zero_iff.mp empty]⟩

end BinaryTarget

end Ink.Control
