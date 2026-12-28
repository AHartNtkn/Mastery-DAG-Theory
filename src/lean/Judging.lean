import SkillModel

/-! What a judgment about a skill or an edge may depend on.

A DAG says which skills there are, what each consists of, and which come before which. It needs no tasks. A list of tasks only
says what the DAG has to cover, so only being complete is relative to it.

A judgment about a skill may depend on that skill and on everything before it, and on nothing else. Later skills, unrelated
skills and tasks make no difference to it. A judgment about an edge may depend on the skill that it leads to, and on everything
before that one. This holds whatever a skill is taken to consist of, and whatever is judged. -/

set_option autoImplicit false

namespace Mastery

open SkillModel

/-- A DAG with what each skill consists of. -/
structure SkillDAG (Content Skill : Type) where
  dag : MasteryDAG Skill
  part : Skill → Content

variable {Content Skill Tasks Verdict : Type}

namespace SkillDAG

/-- Both DAGs teach this skill, with the same skills before it, in the same order and with the same content. -/
structure AlikeUpTo (skill : Skill) (one other : SkillDAG Content Skill) : Prop where
  here : skill ∈ one.dag.vertices
  there : skill ∈ other.dag.vertices
  before : ∀ first second, principalIdeal one.dag skill second → (one.dag.before first second ↔ other.dag.before first second)
  part : ∀ earlier, principalIdeal one.dag skill earlier → one.part earlier = other.part earlier

/-- What is left when only these skills are kept. It is a DAG, whichever skills they are. -/
noncomputable def cut (whole : SkillDAG Content Skill) (kept : Skill → Prop) : SkillDAG Content Skill :=
  open Classical in
  { whole with dag :=
    { vertices := whole.dag.vertices.filter kept
      nodup := whole.dag.nodup.filter _
      before := fun first second => whole.dag.before first second ∧ kept first ∧ kept second
      ends := fun first second ⟨before, one, other⟩ => by
        have := whole.dag.ends first second before
        simp [this, one, other]
      irrefl := fun skill before => whole.dag.irrefl skill before.1
      trans := fun _ _ _ one other => ⟨whole.dag.trans _ _ _ one.1 other.1, one.2.1, other.2.2⟩ } }

/-- If everything before the skills that are kept is kept too, nothing changes up to any of them. -/
theorem cut_alike {whole : SkillDAG Content Skill} {kept : Skill → Prop} (closed : Ideal whole.dag kept) {skill : Skill} (stays : kept skill) :
    AlikeUpTo skill whole (whole.cut kept) where
  here := closed.1 skill stays
  there := by simp [cut, closed.1 skill stays, stays]
  before first second upTo := by
    have second_ : kept second := by
      rcases upTo with rfl | before
      · exact stays
      · exact closed.2 _ _ before stays
    exact ⟨fun before => ⟨before, closed.2 _ _ before second_, second_⟩, (·.1)⟩
  part _ _ := rfl

end SkillDAG

/-- A judgment about a skill depends only on the skill and what comes before it. The tasks are there so that a judgment that
uses them can be tested too. It passes only if they make no difference. Everything in a judgment that varies with the tasks has
to be supplied through them, such as the problems of a model and what comes up on them. Fixing the tasks beforehand and then
calling the judgment local would hide what it depends on. -/
def Local (judge : Tasks → SkillDAG Content Skill → Skill → Verdict) : Prop :=
  ∀ tasks others one other skill, SkillDAG.AlikeUpTo skill one other → judge tasks one skill = judge others other skill

/-- A judgment about an edge depends only on the skill that it leads to and what comes before that. The skill that it comes from
is one of those. -/
def LocalEdge (judge : Tasks → SkillDAG Content Skill → Skill → Skill → Verdict) : Prop :=
  ∀ tasks others one other first second, one.dag.before first second → SkillDAG.AlikeUpTo second one other →
    judge tasks one first second = judge others other first second

/-- Cutting a DAG down changes no judgment about a skill that is kept with everything before it. -/
theorem Local.cut {judge : Tasks → SkillDAG Content Skill → Skill → Verdict} (local_ : Local judge) (tasks : Tasks)
    {whole : SkillDAG Content Skill} {kept : Skill → Prop} (closed : Ideal whole.dag kept) {skill : Skill} (stays : kept skill) :
    judge tasks (whole.cut kept) skill = judge tasks whole skill :=
  (local_ tasks tasks _ _ skill (SkillDAG.cut_alike closed stays)).symm

/-- Nor about an edge into such a skill. -/
theorem LocalEdge.cut {judge : Tasks → SkillDAG Content Skill → Skill → Skill → Verdict} (local_ : LocalEdge judge) (tasks : Tasks)
    {whole : SkillDAG Content Skill} {kept : Skill → Prop} (closed : Ideal whole.dag kept) {first second : Skill}
    (edge : whole.dag.before first second) (stays : kept second) :
    judge tasks (whole.cut kept) first second = judge tasks whole first second :=
  (local_ tasks tasks _ _ first second edge (SkillDAG.cut_alike closed stays)).symm

/-- What a skill consists of is local, however it is measured. -/
theorem content_local (size : Content → Verdict) : Local fun (_ : Tasks) (course : SkillDAG Content Skill) skill => size (course.part skill) :=
  fun _ _ _ _ skill alike => congrArg size (alike.part skill (.inl rfl))

/-- Comparing what the two skills of an edge consist of is local too. -/
theorem contents_local (compare : Content → Content → Verdict) :
    LocalEdge fun (_ : Tasks) (course : SkillDAG Content Skill) first second => compare (course.part first) (course.part second) := by
  intro _ _ one other first second edge alike
  exact congr (congrArg compare (alike.part first (.inr edge))) (alike.part second (.inl rfl))

#print axioms Local.cut
#print axioms LocalEdge.cut
end Mastery
