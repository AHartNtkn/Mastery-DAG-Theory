import Task
import I9.Machine

/-! Realize an independently specified task on I9 paper. No teaching graph
or procedure enters the question or its acceptance criterion. -/
namespace I9

structure Sheet where
  ink : Paper
  width : Nat
  height : Nat

/-- The task author fixes the layout and how to read the answer region.
An unreadable answer fails. The decoder must not use hidden scratch work. -/
structure Layout (I O : Type) where
  print : I → Sheet
  read : Paper → Option O

variable {I O : Type}

/-- A decidable task can judge the result of a paper execution directly.
Universal correctness of a method still requires a proof for all inputs. -/
def questionFor (task : Mastery.Task I O) [∀ i o, Decidable (task i o)]
    (layout : Layout I O) (i : I) : Question :=
  let sheet := layout.print i
  ⟨sheet.ink, sheet.width, sheet.height, fun paper =>
    (layout.read paper).any (fun o => decide (task i o))⟩

theorem accepted_iff (task : Mastery.Task I O) [∀ i o, Decidable (task i o)]
    (layout : Layout I O) (i : I) (paper : Paper) :
    (questionFor task layout i).accepts paper = true ↔
      ∃ o, layout.read paper = some o ∧ task i o := by
  cases h : layout.read paper <;> simp [questionFor, Option.any, h]

/-- Public runs check the final visible paper. A callee replay is exempt. -/
theorem run_accepts {limits : Limits} {lib : Library} {root : Nat}
    {q : Question} {r : Run} (h : run limits lib root q = some r) :
    q.accepts (q.visible r.paper) = true := by
  unfold run at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, _, _, _, accepted, rfl⟩ := h
    simp [guard] at accepted
    exact accepted
  · contradiction

/-- Every successful external execution yields a readable solution of the
original task on that input, independent of the teaching order. -/
theorem run_satisfies {task : Mastery.Task I O} [∀ i o, Decidable (task i o)]
    {layout : Layout I O} {i : I} {limits : Limits} {lib : Library} {root : Nat} {r : Run}
    (h : run limits lib root (questionFor task layout i) = some r) :
    ∃ o, layout.read ((questionFor task layout i).visible r.paper) = some o ∧ task i o :=
  (accepted_iff task layout i _).mp (run_accepts h)

end I9
