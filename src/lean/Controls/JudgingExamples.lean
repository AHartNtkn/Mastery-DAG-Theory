import Programs

/-! The attention that a problem takes while a skill is being learned depends on the tasks, so it isn't a local judgment.

Take times tables before division. A times table answers a product by itself. In a division it is needed as well, but only by a
learner who can divide. The two lists of tasks differ in whether they ask for products. -/

set_option autoImplicit false

namespace Mastery.Controls.Judging

open SkillModel

inductive Question where | product | quotient
  deriving DecidableEq
inductive Step where | table | divide
  deriving DecidableEq

open Classical in
/-- One for the step, and one more if it is still new. -/
noncomputable def takes (automatic : Step → Prop) (step : Step) : Nat := if automatic step then 1 else 2

theorem takes_less {fewer more : Step → Prop} (grows : ∀ step, fewer step → more step) (step : Step) : takes more step ≤ takes fewer step := by
  unfold takes
  by_cases known : fewer step
  · simp [known, grows step known]
  · simp only [known, ite_false]; split <;> omega

noncomputable def cost (automatic : Step → Prop) : Question → Nat
  | .product => takes automatic .table
  | .quotient => takes automatic .divide + takes automatic .table

/-- Quotients are always asked for, and products only if `products` holds. -/
noncomputable def model (products : Bool) : Model (fun _ : Unit => Question) Step where
  Writing := Unit
  content _ := 1
  comesUp _ program step := program step ∧ (step = .divide ∨ products = true ∨ program .divide)
  right _ program _ question := program .table ∧ (question = .quotient → program .divide)
  attention _ automatic _ _ question most := (cost automatic question : Rat) ≤ most
  easier := by
    intro _ fewer more _ _ question most grows enough
    refine Rat.le_trans ?_ enough
    have one := takes_less grows .table
    have two := takes_less grows .divide
    cases question <;> simp only [cost] <;> exact_mod_cast (by omega)

inductive Skill where | tables | division
  deriving DecidableEq

def before : Skill → Skill → Bool
  | .tables, .division => true
  | _, _ => false

/-- Times tables, then division. -/
def skills : SkillDAG (List Step) Skill where
  dag :=
  { vertices := [.tables, .division]
    nodup := by decide
    before := fun first second => before first second = true
    ends := by intro first second _; cases first <;> cases second <;> simp_all [before]
    irrefl := by intro skill; cases skill <;> simp [before]
    trans := by intro one two three; cases one <;> cases two <;> cases three <;> simp [before] }
  part
    | .tables => [.table]
    | .division => [.divide]

def course (products : Bool) : Course (model products) Skill :=
  { skills with anchor := fun _ => .division, taught := fun _ => by simp [skills], writing := () }

/-- The attention that a quotient takes while division is being learned depends on whether the tasks ask for products. -/
theorem learning_depends (products : Bool) : (course products).Learning .division () .quotient 3 ↔ products = true := by
  have known : (course products).automatic ((course products).dag.before · .division) .table ↔ products = true := by
    constructor
    · rintro ⟨skill, earlier, _, _, up⟩
      cases skill <;> simp [course, skills, before] at earlier
      rcases up with it | it | ⟨skill, inside, member⟩
      · simp at it
      · exact it
      · cases skill <;> simp [course, skills, before, Course.program] at inside member
    · rintro rfl
      exact ⟨.tables, rfl, ⟨.tables, .inl rfl, by simp [course, skills]⟩, ⟨.tables, .inl rfl, by simp [course, skills]⟩, .inr (.inl rfl)⟩
  have new : ¬ (course products).automatic ((course products).dag.before · .division) .divide := by
    rintro ⟨skill, earlier, ⟨other, inside, member⟩, _⟩
    cases skill <;> simp [course, skills, before] at earlier
    cases other <;> simp [course, skills, before, Course.program] at inside member
  change ((takes _ .divide + takes _ .table : Nat) : Rat) ≤ 3 ↔ _
  rw [show (3 : Rat) = ((3 : Nat) : Rat) from rfl, Rat.natCast_le_natCast]
  simp only [takes, new, known, ite_false]
  cases products <;> simp

/-- The DAG is the same, and the verdict isn't. -/
theorem learning_not_local : ¬ Local fun products (dag : SkillDAG (List Step) Skill) skill =>
    ∃ this : Course (model products) Skill, this.toSkillDAG = dag ∧ this.Learning skill () .quotient 3 := by
  intro local_
  have := local_ true false skills skills .division ⟨by simp [skills], by simp [skills], fun _ _ _ => Iff.rfl, fun _ _ => rfl⟩
  obtain ⟨this, shape, learns⟩ := this.mp ⟨course true, rfl, (learning_depends true).mpr rfl⟩
  have : (course false).Learning .division () .quotient 3 := by
    obtain ⟨_, _, _, writing⟩ := this
    subst shape
    exact learns
  simpa using (learning_depends false).mp this

#print axioms learning_not_local
end Mastery.Controls.Judging
