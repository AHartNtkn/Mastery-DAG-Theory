import Std

/-! Draft. A task specifies admissible answers. Its input type fixes the domain,
including any preconditions. No lesson names, prerequisite order or cost model. -/
namespace Mastery

abbrev Task (I O : Type) := I → O → Prop

variable {I M O X Y : Type}

def Solves (task : Task I O) (skill : I → O) : Prop :=
  ∀ i, task i (skill i)

/-- Intermediate tasks may admit several answers. The connection to the final
task must work for every permitted intermediate result. -/
theorem composeSkills {first : Task I M} {second : Task M O} {goal : Task I O}
    {f : I → M} {g : M → O} (hf : Solves first f) (hg : Solves second g)
    (link : ∀ i m o, first i m → second m o → goal i o) :
    Solves goal (g ∘ f) :=
  fun i => link i (f i) (g (f i)) (hf i) (hg (f i))

/-- X is what the solver sees, Y is what it writes. -/
structure Presentation (I O X Y : Type) where
  encode : I → X
  decode : Y → O

def Realizes (task : Task I O) (p : Presentation I O X Y) (skill : X → Y) : Prop :=
  Solves task (p.decode ∘ skill ∘ p.encode)

/-- Every set of inputs displayed identically must have a common valid answer.
This can rule out presentations before choosing any particular skill. -/
theorem commonAnswer {task : Task I O} {p : Presentation I O X Y}
    {skill : X → Y} (h : Realizes task p skill) (x : X) :
    ∃ o, ∀ i, p.encode i = x → task i o := by
  refine ⟨p.decode (skill x), ?_⟩
  intro i hi
  rw [← hi]
  exact h i

/-- Attack. Even a lossless presentation can put the whole solution in the
prompt. For any supplied solution the solver can then just read field two. -/
def leak (f : I → O) : Presentation I O (I × O) O :=
  ⟨fun i => (i, f i), id⟩

theorem leakWorks {task : Task I O} {f : I → O} (hf : Solves task f) :
    (∀ i, ((leak f).encode i).1 = i) ∧
    Realizes task (leak f) Prod.snd :=
  ⟨fun _ => rfl, hf⟩

namespace Examples

def addition : Task (Nat × Nat) Nat := fun (a, b) n => n = a + b

example : Realizes addition ⟨Prod.swap, id⟩ (fun (x, y) => x + y) :=
  fun (a, b) => Nat.add_comm b a

-- Omitting the second addend makes addition unsolvable.
example : ¬ ∃ f : Nat → Nat, Realizes addition ⟨Prod.fst, id⟩ f := by
  rintro ⟨f, hf⟩
  obtain ⟨n, hn⟩ := commonAnswer hf 0
  have h0 : n = 0 := hn (0, 0) rfl
  have h1 : n = 1 := hn (0, 1) rfl
  omega

-- Vocabulary exercise. Translate an English greeting into Spanish.
inductive Greeting where | hello | goodMorning

def translate : Task Greeting String
  | .hello, s => s = "hola"
  | .goodMorning, s => s = "buenos días" ∨ s = "buen día"

def choose : Greeting → String
  | .hello => "hola"
  | .goodMorning => "buen día"

-- The learner also has to produce a punctuated exclamation.
def exclaim (s : String) := "¡" ++ s ++ "!"

example : Solves (fun i out => ∃ s, translate i s ∧ out = exclaim s) (exclaim ∘ choose) := by
  refine composeSkills (f := choose) (g := exclaim)
    (first := translate) (second := fun s out => out = exclaim s) ?_ ?_ ?_
  · intro i
    cases i
    · rfl
    · exact Or.inr rfl
  · exact fun _ => rfl
  · exact fun _ s _ hs ho => ⟨s, hs, ho⟩

end Examples
end Mastery
