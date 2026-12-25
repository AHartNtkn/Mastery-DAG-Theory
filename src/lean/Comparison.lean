import Std

/-! Draft. Cross-DAG comparison for a fixed public experiment. -/

namespace Comparison

abbrev NQ := {r : Rat // 0 ≤ r}
structure Cost where
  p : NQ
  l : NQ
  u : NQ
  m : NQ
def Cost.zero : Cost :=
  let z : NQ := ⟨0, by decide⟩
  ⟨z, z, z, z⟩
def Cost.add (x y : Cost) : Cost :=
  ⟨⟨x.p.val + y.p.val, Rat.add_nonneg x.p.property y.p.property⟩, max x.l y.l,
   ⟨x.u.val + y.u.val, Rat.add_nonneg x.u.property y.u.property⟩, max x.m y.m⟩
def Cost.le (x y : Cost) : Prop :=
  x.p ≤ y.p ∧ x.l ≤ y.l ∧ x.u ≤ y.u ∧ x.m ≤ y.m
variable {E X T V S : Type} {I M : T → Type}
inductive Demand (T : Type) where
  | node (n : Nat) (tag : Fin (n+1) → T) (d : Fin (n+1) → Nat)
      (child : (i : Fin (n+1)) → Fin (d i) → Demand T)
def Prescription (V : Type) (M : T → Type) : Demand T → Type
  | .node _ t _ q => List V × ((i : _) → M (t i)) ×
      ((i : _) → (j : _) → Prescription V M (q i j))
abbrev Path := List (Nat × Nat)
abbrev Limit (I : T → Type) := Path → List (Sigma I) → Cost → Prop
def Downward (L : Limit I) (below : Cost → Cost → Prop := Cost.le) :=
  ∀ h l {k k'}, below k' k → L h l k → L h l k'
structure Ops (view : E → X) (V S : Type) (I M : T → Type) where
  init : E → S
  front : S → V → Prop
  learn : S → V → Option (S × Cost)
  learn_front : ∀ s a r k, learn s a = some (r, k) → front s a
  call : S → (t : T) → M t → I t → Option (S × Cost)
  allowed : X → (q : Demand T) → Prescription V M q → Prop
  fee : X → (q : Demand T) → Prescription V M q → Path → Cost
variable {view : E → X} (o : Ops view V S I M)
inductive Reach (e : E) (b : NQ) : S → Prop where
  | start : Reach e b (o.init e)
  | step {s s' : S} {k : Cost} : Reach e b s → k.l ≤ b →
      ((∃ a, o.front s a ∧ o.learn s a = some (s', k)) ∨
       (∃ t f i, o.call s t f i = some (s', k))) → Reach e b s'
def Study (as : List V) (s : S) (k : Cost) : Option (S × Cost) :=
  as.foldlM (fun (w : S × Cost) a => (o.learn w.1 a).map
    fun y => (y.1, Cost.add w.2 y.2)) (s, k)

def PassNode (L : Limit I) (c : Path → Cost) :
    (q : Demand T) → Prescription V M q → Path → S → Cost → List (Sigma I) → Prop
  | .node _ t _ q, (as, f, next), h, s, k, log =>
    ∃ r z, Study o as s (Cost.add k (c h)) = some (r,z) ∧
    ∀ i x, ∃ r' u, o.call r (t i) (f i) x = some (r',u) ∧
      let l := log ++ [⟨t i,x⟩]
      L h l (Cost.add z u) ∧ ∀ j, PassNode L c (q i j) (next i j)
        (h ++ [(i.val,j.val)]) r' (Cost.add z u) l
def Uses (a : V) : (q : Demand T) → Prescription V M q → Prop
  | .node _ _ _ q, (as, _, next) => a ∈ as ∨ ∃ i j, Uses a (q i j) (next i j)
def Ready (e : E) (b : NQ) (q : Demand T) (p : Prescription V M q) :=
  ∀ a, Uses a q p → ∀ s, Reach o e b s → o.front s a →
    ∃ r k, o.learn s a = some (r,k) ∧ k.l ≤ b
def Pass (H : E → Prop) (q : Demand T) (L : Limit I) (b : Option NQ) :=
  let L' : Limit I := fun h l k => L h l k ∧ ∀ a, b = some a → k.l ≤ a
  ∀ x, (∃ e, H e ∧ view e = x) → ∃ p, o.allowed x q p ∧
    ∀ e, H e → view e = x →
      PassNode o L' (o.fee x q p) q p [] (o.init e) Cost.zero [] ∧
      (∀ a, b = some a → Ready o e a q p)
def Deliver (H : E → Prop) (q : Demand T) (L : Limit I) := Pass o H q L none
def Dominates {Q : Type} (D C : Q → Prop) := ∀ t, C t → D t
infix:50 " ≽ " => Dominates
def Certified {W Q : Type} (D C : W → Q → Prop) :=
  Nonempty W ∧ ∀ w, (D w ≽ C w) ∧ ∃ t, D w t ∧ ¬ C w t

def StrictDominates {Q : Type} (D C : Q → Prop) :=
  D ≽ C ∧ ∃ t, D t ∧ ¬ C t
infix:50 " ≻ " => StrictDominates

/-- Advice is evaluated on the public observation for the current offer. -/
def Exposed {O : Type} (obs : S → O)
    (Show : X → (q : Demand T) → Prescription V M q → O → V → Prop)
    (H : E → Prop) (q : Demand T) (L : Limit I) (b : Option NQ) :=
  let L' : Limit I := fun h l k => L h l k ∧ ∀ a, b = some a → k.l ≤ a
  ∀ x, (∃ e, H e ∧ view e = x) → ∃ p, o.allowed x q p ∧
    ∀ e, H e → view e = x →
      PassNode o L' (o.fee x q p) q p [] (o.init e) Cost.zero [] ∧
      (∀ a, b = some a → ∀ v s, Uses v q p ∨ Show x q p (obs s) v →
        Reach o e a s → o.front s v → ∃ r k, o.learn s v = some (r,k) ∧ k.l ≤ a)

private theorem nqMax_le {a b c : NQ} : max a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  change max a.val b.val ≤ c.val ↔ _
  rw [Rat.max_def]
  split
  · next h => exact ⟨fun k => ⟨Rat.le_trans h k, k⟩, And.right⟩
  · next h =>
    have h' := (Rat.le_total (a := a.val) (b := b.val)).resolve_left h
    exact ⟨fun k => ⟨k, Rat.le_trans h' k⟩, And.left⟩

private theorem nqMax_left (a b : NQ) : a ≤ max a b :=
  (nqMax_le.mp (Rat.le_refl)).1
private theorem nqMax_right (a b : NQ) : b ≤ max a b :=
  (nqMax_le.mp (Rat.le_refl)).2

namespace Cost

theorem le_refl (x : Cost) : x.le x :=
  ⟨Rat.le_refl, Rat.le_refl, Rat.le_refl, Rat.le_refl⟩

theorem le_trans {x y z : Cost} (h : x.le y) (g : y.le z) : x.le z :=
  ⟨Rat.le_trans h.1 g.1, Rat.le_trans h.2.1 g.2.1,
   Rat.le_trans h.2.2.1 g.2.2.1, Rat.le_trans h.2.2.2 g.2.2.2⟩

private theorem extVal {x y : Cost} (p : x.p.val = y.p.val) (l : x.l.val = y.l.val)
    (u : x.u.val = y.u.val) (m : x.m.val = y.m.val) : x = y := by
  cases x
  cases y
  congr <;> apply Subtype.ext <;> assumption

private theorem max_zero_left (a : NQ) : max (⟨0, by decide⟩ : NQ) a = a := by
  apply Subtype.ext
  change max (0 : Rat) a.val = a.val
  rw [Rat.max_def, ite_eq_left a.property]

private theorem max_zero_right (a : NQ) : max a (⟨0, by decide⟩ : NQ) = a :=
  Subtype.ext (Rat.le_antisymm (nqMax_le.mpr ⟨Rat.le_refl, a.property⟩)
    (nqMax_left _ _))

theorem zero_add (x : Cost) : zero.add x = x :=
  extVal (Rat.zero_add _) (congrArg Subtype.val (max_zero_left _))
    (Rat.zero_add _) (congrArg Subtype.val (max_zero_left _))

theorem add_zero (x : Cost) : x.add zero = x :=
  extVal (Rat.add_zero _) (congrArg Subtype.val (max_zero_right _))
    (Rat.add_zero _) (congrArg Subtype.val (max_zero_right _))

private theorem nqMax_assoc (a b c : NQ) : max (max a b) c = max a (max b c) := by
  apply Subtype.ext
  apply Rat.le_antisymm
  · exact nqMax_le.mpr ⟨nqMax_le.mpr ⟨nqMax_left _ _,
      Rat.le_trans (nqMax_left b c) (nqMax_right _ _)⟩,
      Rat.le_trans (nqMax_right b c) (nqMax_right _ _)⟩
  · exact nqMax_le.mpr ⟨Rat.le_trans (nqMax_left a b) (nqMax_left _ _),
      nqMax_le.mpr ⟨Rat.le_trans (nqMax_right a b) (nqMax_left _ _), nqMax_right _ _⟩⟩

theorem add_assoc (x y z : Cost) : (x.add y).add z = x.add (y.add z) :=
  extVal (Rat.add_assoc ..) (congrArg Subtype.val (nqMax_assoc ..))
    (Rat.add_assoc ..) (congrArg Subtype.val (nqMax_assoc ..))

theorem le_add_left (x y : Cost) : x.le (x.add y) :=
  ⟨(by change (_ : Rat) ≤ _ + _; simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := x.p.val)).mpr y.p.property), nqMax_left _ _,
   (by change (_ : Rat) ≤ _ + _; simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := x.u.val)).mpr y.u.property), nqMax_left _ _⟩

theorem le_add_right (x y : Cost) : y.le (x.add y) :=
  ⟨(by change (_ : Rat) ≤ _ + _; simpa only [Rat.zero_add] using (Rat.add_le_add_right (c := y.p.val)).mpr x.p.property), nqMax_right _ _,
   (by change (_ : Rat) ≤ _ + _; simpa only [Rat.zero_add] using (Rat.add_le_add_right (c := y.u.val)).mpr x.u.property), nqMax_right _ _⟩

theorem add_le_add {x x' y y' : Cost} (hx : x.le x') (hy : y.le y') :
    (x.add y).le (x'.add y') :=
  ⟨Rat.le_trans (Rat.add_le_add_right.mpr hx.1) (Rat.add_le_add_left.mpr hy.1),
   nqMax_le.mpr ⟨Rat.le_trans hx.2.1 (nqMax_left _ _),
                 Rat.le_trans hy.2.1 (nqMax_right _ _)⟩,
   Rat.le_trans (Rat.add_le_add_right.mpr hx.2.2.1) (Rat.add_le_add_left.mpr hy.2.2.1),
   nqMax_le.mpr ⟨Rat.le_trans hx.2.2.2 (nqMax_left _ _),
                 Rat.le_trans hy.2.2.2 (nqMax_right _ _)⟩⟩

end Cost

variable {Q W : Type} {A B C D : Q → Prop}

theorem dominates_refl : D ≽ D := fun _ h => h
theorem dominates_trans (hd : D ≽ C) (hc : C ≽ B) : D ≽ B :=
  fun t h => hd t (hc t h)
theorem strictDominates_irrefl : ¬ D ≻ D := fun ⟨_, _, h, hn⟩ => hn h
theorem strictDominates_trans (hd : D ≻ C) (hc : C ≻ B) : D ≻ B := by
  obtain ⟨t, ht, hn⟩ := hd.2
  exact ⟨dominates_trans hd.1 hc.1, t, ht, fun hb => hn (hc.1 t hb)⟩
theorem dominates_antisymm_iff : D ≽ C ∧ C ≽ D ↔ ∀ t, D t ↔ C t :=
  ⟨fun h t => ⟨h.2 t, h.1 t⟩, fun h => ⟨fun t => (h t).mpr, fun t => (h t).mp⟩⟩
theorem dominates_restrict (h : D ≽ C) (Q' : Q → Prop) :
    (fun t : Subtype Q' => D t.val) ≽ (fun t : Subtype Q' => C t.val) :=
  fun t => h t.val

theorem certified_sound {D C : W → Q → Prop} (h : Certified D C) :
    (∀ w, D w ≻ C w) ∧ ∃ w, D w ≻ C w := by
  obtain ⟨⟨w⟩, all⟩ := h
  exact ⟨all, w, all w⟩

theorem certified_bounds {D C : W → Q → Prop} {HC LD : Q → Prop}
    (worlds : Nonempty W) (c : ∀ w, HC ≽ C w)
    (d : ∀ w, D w ≽ LD) (incl : LD ≽ HC)
    (gap : ∃ t, LD t ∧ ¬ HC t) : Certified D C := by
  obtain ⟨t, lo, hi⟩ := gap
  exact ⟨worlds, fun w => ⟨dominates_trans (d w) (dominates_trans incl (c w)),
    t, d w t lo, fun ht => hi (c w t ht)⟩⟩

theorem worldwise_not_uniform :
    let D := fun w t : Bool => w = t
    let C := fun _ _ : Bool => False
    Certified D C ∧ ¬ ∃ t, ∀ w, D w t ∧ ¬ C w t := by
  refine ⟨⟨⟨false⟩, fun w => ⟨fun _ h => h.elim, w, rfl, id⟩⟩, ?_⟩
  rintro ⟨t, h⟩
  cases t
  · cases (h true).1
  · cases (h false).1

theorem sharp_limit {Inst Obs : Type} (obs : Inst → Obs) (A B : Inst → Prop) :
    (∃ loss : Obs → Prop, (∀ x, A x → ¬ loss (obs x)) ∧ (∀ x, B x → loss (obs x))) ↔
    ∀ x y, A x → B y → obs x ≠ obs y := by
  constructor
  · rintro ⟨loss, avoid, detect⟩ x y ha hb eq
    exact avoid x ha (eq.symm ▸ detect y hb)
  · intro disjoint
    exact ⟨fun z => ∃ y, B y ∧ obs y = z,
      fun x ha ⟨y, hb, eq⟩ => disjoint x y ha hb eq.symm, fun y hb => ⟨y, hb, rfl⟩⟩

theorem passNode_mono {L L' : Limit I} (weak : ∀ h l k, L h l k → L' h l k)
    {c q p h s k log} (hs : PassNode o L c q p h s k log) :
    PassNode o L' c q p h s k log := by
  induction q generalizing h s k log with
  | node n t d child ih =>
    obtain ⟨r, z, fold, calls⟩ := hs
    exact ⟨r, z, fold, fun i x => by
      obtain ⟨r', u, call, check, next⟩ := calls i x
      exact ⟨r', u, call, weak _ _ _ check, fun j => ih i j (next j)⟩⟩

theorem pass_mono {H q b} {L L' : Limit I} (weak : ∀ h l k, L h l k → L' h l k)
    (hs : Pass o H q L b) : Pass o H q L' b := by
  intro x occupied
  obtain ⟨p, allowed, pass⟩ := hs x occupied
  refine ⟨p, allowed, fun e he hx => ?_⟩
  obtain ⟨node, ready⟩ := pass e he hx
  exact ⟨passNode_mono o (fun h l k check => ⟨weak h l k check.1, check.2⟩) node, ready⟩

theorem exposed_implies_pass {O : Type} {obs : S → O}
    {Show : X → (q : Demand T) → Prescription V M q → O → V → Prop} {H q L b}
    (exposed : Exposed o obs Show H q L b) : Pass o H q L b := by
  intro x occupied
  obtain ⟨p, allowed, plays⟩ := exposed x occupied
  refine ⟨p, allowed, fun e he hx => ?_⟩
  obtain ⟨node, ready⟩ := plays e he hx
  exact ⟨node, fun a eq v used s reached front =>
    ready a eq v s (.inl used) reached front⟩

theorem exposed_selected {O : Type} (obs : S → O) {H q L b} :
    Exposed o obs (fun _ q p _ v => Uses v q p) H q L b ↔ Pass o H q L b := by
  refine ⟨exposed_implies_pass o, ?_⟩
  intro pass x occupied
  obtain ⟨p, allowed, plays⟩ := pass x occupied
  refine ⟨p, allowed, fun e he hx => ?_⟩
  obtain ⟨node, ready⟩ := plays e he hx
  exact ⟨node, fun a eq v s used => ready a eq v (used.elim id id) s⟩

theorem pass_iff_view_fibers {H q L b} :
    Pass o H q L b ↔
    ∀ x, (∃ e, H e ∧ view e = x) → Pass o (fun e => H e ∧ view e = x) q L b := by
  constructor
  · intro hs x _ y ⟨e, he, hy⟩
    obtain ⟨p, allowed, pass⟩ := hs y ⟨e, he.1, hy⟩
    exact ⟨p, allowed, fun e h => pass e h.1⟩
  · intro hs x occupied
    obtain ⟨e, he, hx⟩ := occupied
    obtain ⟨p, allowed, pass⟩ := hs x ⟨e, he, hx⟩ x ⟨e, ⟨he, hx⟩, hx⟩
    exact ⟨p, allowed, fun e he hx => pass e ⟨he, hx⟩ hx⟩

private theorem study_nil : Study o [] s k = some (s, k) := rfl

private theorem study_cons :
    Study o (a :: as) s k = (o.learn s a).bind
      (fun (r, u) => Study o as r (k.add u)) := by
  cases h : o.learn s a <;> simp [Study, h, List.foldlM_cons, bind]

private theorem study_append (as bs : List V) :
    Study o (as ++ bs) s k = (Study o as s k).bind (fun (r, z) => Study o bs r z) := by
  induction as generalizing s k with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, study_cons]
    cases h : o.learn s a with
    | none => rfl
    | some out => exact ih

private theorem study_le {as s k r z} (h : Study o as s k = some (r, z)) : k.le z := by
  induction as generalizing s k with
  | nil => cases h; exact Cost.le_refl _
  | cons a as ih =>
    rw [study_cons] at h
    cases he : o.learn s a with
    | none => simp [he] at h
    | some out =>
      obtain ⟨s', u⟩ := out
      rw [he] at h
      exact Cost.le_trans (Cost.le_add_left _ _) (ih h)

private theorem study_invariant {P : S → Prop} {B : Cost → Prop}
    (down : ∀ {x y}, x.le y → B y → B x)
    (step : ∀ {s a r u}, o.learn s a = some (r, u) → B u → P s → P r)
    {as s k r z} (h : Study o as s k = some (r, z)) (hz : B z) (hs : P s) : P r := by
  induction as generalizing s k with
  | nil => cases h; exact hs
  | cons a as ih =>
    rw [study_cons] at h
    cases he : o.learn s a with
    | none => simp [he] at h
    | some out =>
      obtain ⟨s', u⟩ := out
      rw [he] at h
      exact ih h (step he (down (Cost.le_trans (Cost.le_add_right _ _) (study_le o h)) hz) hs)

private theorem study_reach {e b as s k r z} (h : Study o as s k = some (r, z))
    (hz : z.l ≤ b) (hs : Reach o e b s) : Reach o e b r :=
  study_invariant o (B := fun u => u.l ≤ b) (fun le bound => Rat.le_trans le.2.1 bound)
    (fun h fit reached => .step reached fit (.inl ⟨_, o.learn_front _ _ _ _ h, h⟩)) h hz hs

theorem passNode_reach (inputs : ∀ t, Nonempty (I t)) {e b L c n tags d child}
    (bound : ∀ h l k, L h l k → k.l ≤ b)
    {p : Prescription V M (.node n tags d child)} {h s k log}
    (pass : PassNode o L c (.node n tags d child) p h s k log)
    (initial : Reach o e b s) :
    ∃ r z, Study o p.1 s (k.add (c h)) = some (r, z) ∧ Reach o e b r ∧
      (∀ pre rest r' z', p.1 = pre ++ rest →
        Study o pre s (k.add (c h)) = some (r', z') → Reach o e b r') ∧
      ∀ i input r' u, o.call r (tags i) (p.2.1 i) input = some (r', u) →
        Reach o e b r' ∧ (z.add u).l ≤ b := by
  obtain ⟨r, z, fold, calls⟩ := pass
  have checked : ∀ i input r' u, o.call r (tags i) (p.2.1 i) input = some (r', u) →
      (z.add u).l ≤ b := by
    intro i input r' u eq
    obtain ⟨r'', u', call, check, _⟩ := calls i input
    rw [eq] at call
    cases call
    exact bound _ _ _ check
  let i : Fin (n+1) := 0
  obtain ⟨input⟩ := inputs (tags i)
  obtain ⟨r', u, call, _, _⟩ := calls i input
  have hz := Rat.le_trans (Cost.le_add_left z u).2.1 (checked i input r' u call)
  have reached := study_reach o fold hz initial
  refine ⟨r, z, fold, reached, ?_, ?_⟩
  · intro pre rest r' z' eq prefixFold
    rw [eq, study_append, prefixFold] at fold
    exact study_reach o prefixFold (Rat.le_trans (study_le o fold).2.1 hz) initial
  · intro i input r' u eq
    have total := checked i input r' u eq
    exact ⟨.step reached (Rat.le_trans (Cost.le_add_right z u).2.1 total)
      (.inr ⟨_, _, _, eq⟩), total⟩

/-- A state on any successful partial play, including each lesson prefix and
the state immediately after a call, before the examiner chooses a child. -/
inductive PlayPrefix (c : Path → Cost) :
    (q : Demand T) → Prescription V M q → Path → S → Cost → S → Prop where
  | study {n tags d child} {p : Prescription V M (.node n tags d child)} {h s k r z pre rest} :
      p.1 = pre ++ rest → Study o pre s (k.add (c h)) = some (r, z) →
      PlayPrefix c (.node n tags d child) p h s k r
  | call {n tags d child} {p : Prescription V M (.node n tags d child)} {h s k r z r' u i input} :
      Study o p.1 s (k.add (c h)) = some (r, z) →
      o.call r (tags i) (p.2.1 i) input = some (r', u) →
      PlayPrefix c (.node n tags d child) p h s k r'
  | descend {n tags d child} {p : Prescription V M (.node n tags d child)}
      {h s k r z r' u i input j target} :
      Study o p.1 s (k.add (c h)) = some (r, z) →
      o.call r (tags i) (p.2.1 i) input = some (r', u) →
      PlayPrefix c (child i j) (p.2.2 i j) (h ++ [(i.val,j.val)]) r' (z.add u) target →
      PlayPrefix c (.node n tags d child) p h s k target

theorem playPrefix_reach (inputs : ∀ t, Nonempty (I t)) {e b L c q p h s k log r}
    (bound : ∀ h l k, L h l k → k.l ≤ b) (pass : PassNode o L c q p h s k log)
    (initial : Reach o e b s) (play : PlayPrefix o c q p h s k r) :
    Reach o e b r := by
  induction play generalizing log with
  | study eq fold =>
    obtain ⟨_, _, _, _, prefixes, _⟩ := passNode_reach o inputs bound pass initial
    exact prefixes _ _ _ _ eq fold
  | call fold call =>
    obtain ⟨_, _, computed, _, _, calls⟩ := passNode_reach o inputs bound pass initial
    rw [fold] at computed
    cases computed
    exact (calls _ _ _ _ call).1
  | descend fold call _ ih =>
    obtain ⟨_, _, computed, _, _, calls⟩ := passNode_reach o inputs bound pass initial
    rw [fold] at computed
    cases computed
    have reachable := (calls _ _ _ _ call).1
    obtain ⟨_, _, computed, continuations⟩ := pass
    rw [fold] at computed
    cases computed
    obtain ⟨_, _, called, _, children⟩ := continuations _ _
    rw [call] at called
    cases called
    exact ih (children _) reachable

theorem pass_playPrefix_reach (inputs : ∀ t, Nonempty (I t)) {H q L b}
    (pass : Pass o H q L (some b)) :
    ∀ x, (∃ e, H e ∧ view e = x) → ∃ p, o.allowed x q p ∧
      ∀ e, H e → view e = x →
        PassNode o (fun h l k => L h l k ∧ k.l ≤ b) (o.fee x q p)
          q p [] (o.init e) Cost.zero [] ∧ Ready o e b q p ∧
        ∀ r, PlayPrefix o (o.fee x q p) q p [] (o.init e) Cost.zero r → Reach o e b r := by
  intro x occupied
  obtain ⟨p, allowed, plays⟩ := pass x occupied
  refine ⟨p, allowed, fun e he hx => ?_⟩
  obtain ⟨node, ready⟩ := plays e he hx
  have node' := passNode_mono o (L' := fun h l k => L h l k ∧ k.l ≤ b)
    (fun _ _ _ h => ⟨h.1, h.2 b rfl⟩) node
  exact ⟨node', ready b rfl, fun _ play =>
    playPrefix_reach o inputs (fun _ _ _ h => h.2) node' .start play⟩

theorem reach_empty_only_calls (empty : ∀ s a, o.learn s a = none)
    {R : Type} (res : S → R → Prop) (base : E → R → Prop)
    (entry : ∀ e r, res (o.init e) r → base e r)
    (call : ∀ s t f i s' k r, o.call s t f i = some (s', k) → res s' r → res s r)
    {e b s} (reach : Reach o e b s) : ∀ r, res s r → base e r := by
  induction reach with
  | start => exact entry e
  | step _ _ action ih =>
    rcases action with ⟨a, _, learn⟩ | ⟨t, f, i, run⟩
    · simp [empty] at learn
    · exact fun r hr => ih r (call _ t f i _ _ r run hr)

theorem empty_dag_baseline (empty : ∀ s a, o.learn s a = none)
    {R : Type} (res : S → R → Prop) (base : E → R → Prop)
    (entry : ∀ e r, res (o.init e) r → base e r)
    (call : ∀ s t f i s' k r, o.call s t f i = some (s', k) → res s' r → res s r)
    {e c q p r} (play : PlayPrefix o c q p [] (o.init e) Cost.zero r) :
    ∀ z, res r z → base e z := by
  have unchanged {as s k r z} (fold : Study o as s k = some (r, z)) : s = r := by
    cases as with
    | nil => cases fold; rfl
    | cons => simp [study_cons, empty] at fold
  generalize [] = h at play
  generalize Cost.zero = k at play
  generalize hs : o.init e = s at play
  have inv : ∀ z, res s z → base e z := hs ▸ entry e
  clear hs
  induction play with
  | study _ fold => exact unchanged fold ▸ inv
  | call fold run => exact fun z hz => (unchanged fold ▸ inv) z (call _ _ _ _ _ _ z run hz)
  | descend fold run _ ih =>
    exact ih (fun z hz => (unchanged fold ▸ inv) z (call _ _ _ _ _ _ z run hz))

section Transport

variable {V₁ V₂ S₁ S₂ : Type}
variable {o₁ : Ops view V₁ S₁ I M} {o₂ : Ops view V₂ S₂ I M}

/-- A cumulative charge at an actual demonstration on the offer. -/
inductive CheckAt (c : Path → Cost) :
    (q : Demand T) → Prescription V M q → Path → S → Cost → List (Sigma I) →
      Path → List (Sigma I) → Cost → Prop where
  | here {n tags d child} {p : Prescription V M (.node n tags d child)}
      {h s k log r z r' u i input} :
      Study o p.1 s (k.add (c h)) = some (r, z) →
      o.call r (tags i) (p.2.1 i) input = some (r', u) →
      CheckAt c (.node n tags d child) p h s k log h (log ++ [⟨tags i, input⟩]) (z.add u)
  | later {n tags d child} {p : Prescription V M (.node n tags d child)}
      {h s k log r z r' u i input j h' log' total} :
      Study o p.1 s (k.add (c h)) = some (r, z) →
      o.call r (tags i) (p.2.1 i) input = some (r', u) →
      CheckAt c (child i j) (p.2.2 i j) (h ++ [(i.val,j.val)]) r' (z.add u)
        (log ++ [⟨tags i,input⟩]) h' log' total →
      CheckAt c (.node n tags d child) p h s k log h' log' total

theorem passNode_iff_checks {L c q p h s k log} :
    PassNode o L c q p h s k log ↔
    PassNode o (fun _ _ _ => True) c q p h s k log ∧
      ∀ h' log' total, CheckAt o c q p h s k log h' log' total → L h' log' total := by
  constructor
  · intro pass
    refine ⟨passNode_mono o (fun _ _ _ _ => trivial) pass, fun _ _ _ check => ?_⟩
    induction check with
    | here fold call =>
      obtain ⟨_, _, fold', calls⟩ := pass
      rw [fold] at fold'
      cases fold'
      obtain ⟨_, _, call', check, _⟩ := calls _ _
      rw [call] at call'
      cases call'
      exact check
    | later fold call _ ih =>
      obtain ⟨_, _, fold', calls⟩ := pass
      rw [fold] at fold'
      cases fold'
      obtain ⟨_, _, call', _, children⟩ := calls _ _
      rw [call] at call'
      cases call'
      exact ih (children _)
  · rintro ⟨runs, check⟩
    induction q generalizing h s k log with
    | node n tags d child ih =>
      obtain ⟨r, z, fold, calls⟩ := runs
      refine ⟨r, z, fold, fun i input => ?_⟩
      obtain ⟨r', u, call, _, children⟩ := calls i input
      exact ⟨r', u, call, check _ _ _ (.here fold call),
        fun j => ih i j (children j) (fun _ _ _ next => check _ _ _ (.later fold call next))⟩

private theorem pass_of_offers {H q L b}
    (transport : ∀ x, (∃ e, H e ∧ view e = x) →
      ∀ p, o₁.allowed x q p →
      (∀ e, H e → view e = x →
        PassNode o₁ (fun h l k => L h l k ∧ ∀ a, b = some a → k.l ≤ a)
          (o₁.fee x q p) q p [] (o₁.init e) Cost.zero [] ∧
        (∀ a, b = some a → Ready o₁ e a q p)) →
      ∃ p', o₂.allowed x q p' ∧ ∀ e, H e → view e = x →
        PassNode o₂ (fun h l k => L h l k ∧ ∀ a, b = some a → k.l ≤ a)
          (o₂.fee x q p') q p' [] (o₂.init e) Cost.zero [] ∧
        (∀ a, b = some a → Ready o₂ e a q p'))
    (pass : Pass o₁ H q L b) : Pass o₂ H q L b := by
  intro x occupied
  obtain ⟨p, allowed, plays⟩ := pass x occupied
  exact transport x occupied p allowed plays

/-- Each destination check must match a source check on the same public path
and inputs, with no greater cumulative cost. Readiness is for the new offer. -/
theorem pass_transport {H q b} {L : Limit I}
    (down : Downward L)
    (offers : ∀ x, (∃ e, H e ∧ view e = x) → ∀ p, o₁.allowed x q p →
      (∀ e, H e → view e = x →
        PassNode o₁ (fun h l k => L h l k ∧ ∀ a, b = some a → k.l ≤ a)
          (o₁.fee x q p) q p [] (o₁.init e) Cost.zero [] ∧
        (∀ a, b = some a → Ready o₁ e a q p)) →
      ∃ p', o₂.allowed x q p' ∧ ∀ e, H e → view e = x →
        PassNode o₂ (fun _ _ _ => True) (o₂.fee x q p') q p' []
          (o₂.init e) Cost.zero [] ∧
        (∀ h l k', CheckAt o₂ (o₂.fee x q p') q p' [] (o₂.init e) Cost.zero [] h l k' →
          ∃ k, CheckAt o₁ (o₁.fee x q p) q p [] (o₁.init e) Cost.zero [] h l k ∧ k'.le k) ∧
        (∀ a, b = some a → Ready o₂ e a q p'))
    (pass : Pass o₁ H q L b) : Pass o₂ H q L b := by
  apply pass_of_offers (o₁ := o₁) (o₂ := o₂) _ pass
  intro x occupied p allowed plays
  obtain ⟨p', allowed', matched⟩ := offers x occupied p allowed plays
  refine ⟨p', allowed', fun e he hx => ?_⟩
  obtain ⟨runs, charges, ready⟩ := matched e he hx
  have checks := ((passNode_iff_checks o₁).mp (plays e he hx).1).2
  refine ⟨(passNode_iff_checks o₂).mpr ⟨runs, fun h l k' ck => ?_⟩, ready⟩
  obtain ⟨k, ck', le⟩ := charges h l k' ck
  obtain ⟨limit, peak⟩ := checks h l k ck'
  exact ⟨down h l le limit, fun a eq => Rat.le_trans le.2.1 (peak a eq)⟩

def Prescription.mapLessons (f : V₁ → List V₂) :
    (q : Demand T) → Prescription V₁ M q → Prescription V₂ M q
  | .node _ _ _ child, (as, methods, next) =>
    (as.flatMap f, methods, fun i j => mapLessons f (child i j) (next i j))

private theorem mapLessons_singleton (q : Demand T) (p : Prescription V M q) :
    Prescription.mapLessons (fun a => [a]) q p = p := by
  induction q with
  | node n tags d child ih =>
    obtain ⟨as, f, next⟩ := p
    simp [Prescription.mapLessons, ih]; rfl

private theorem study_simulate {K : Cost → Cost → Prop} {B : Cost → Prop} {R : S₁ → S₂ → Prop} {f : V₁ → List V₂}
    (down : ∀ {x y}, x.le y → B y → B x)
    (step : ∀ {s s' a r u k z}, R s s' → o₁.learn s a = some (r, u) →
      B u → K z k → ∃ r' z', Study o₂ (f a) s' z = some (r', z') ∧
        R r r' ∧ K z' (k.add u))
    {as s s' k z r u} (related : R s s') (cost : K z k)
    (fold : Study o₁ as s k = some (r, u)) (bound : B u) :
    ∃ r' u', Study o₂ (as.flatMap f) s' z = some (r', u') ∧ R r r' ∧ K u' u := by
  induction as generalizing s s' k z with
  | nil => cases fold; exact ⟨_, _, rfl, related, cost⟩
  | cons a as ih =>
    rw [study_cons] at fold
    cases learn : o₁.learn s a with
    | none => simp [learn] at fold
    | some out =>
      obtain ⟨r₁, u₁⟩ := out
      rw [learn] at fold
      have fit := down (Cost.le_trans (Cost.le_add_right _ _) (study_le o₁ fold)) bound
      obtain ⟨r₂, z₂, block, rel, le⟩ := step related learn fit cost
      obtain ⟨r', u', tail, rel', le'⟩ := ih rel le fold
      exact ⟨r', u', by rw [List.flatMap_cons, study_append, block]; exact tail, rel', le'⟩

/-- A lesson may be replaced by a fixed block. Calls preserve the public log
and examiner branches. Only source transitions within the check bound are needed. -/
private theorem passNode_simulate (inputs : ∀ t, Nonempty (I t))
    {K : Cost → Cost → Prop} {B : Cost → Prop} {R : S₁ → S₂ → Prop} {f : V₁ → List V₂}
    {L L' : Limit I} {c c' : Path → Cost}
    (down : ∀ {x y}, x.le y → B y → B x)
    (checks : ∀ h l k, L h l k → B k)
    (limits : ∀ h l {k k'}, K k' k → L h l k → L' h l k')
    (add : ∀ {x y z w}, K x y → K z w → K (x.add z) (y.add w))
    (fees : ∀ h, K (c' h) (c h))
    (learn : ∀ {s s' a r u k z}, R s s' → o₁.learn s a = some (r, u) →
      B u → K z k → ∃ r' z', Study o₂ (f a) s' z = some (r', z') ∧
        R r r' ∧ K z' (k.add u))
    (call : ∀ {s s' t method i r u}, R s s' → o₁.call s t method i = some (r, u) →
      B u → ∃ r' u', o₂.call s' t method i = some (r', u') ∧ R r r' ∧ K u' u)
    {q p h s s' k k' log} (related : R s s') (cost : K k' k)
    (pass : PassNode o₁ L c q p h s k log) :
    PassNode o₂ L' c' q (Prescription.mapLessons f q p) h s' k' log := by
  induction q generalizing h s s' k k' log with
  | node n tags d child ih =>
    obtain ⟨r, z, fold, calls⟩ := pass
    obtain ⟨input⟩ := inputs (tags (0 : Fin (n+1)))
    obtain ⟨_, u, _, check, _⟩ := calls 0 input
    obtain ⟨r', z', fold', rel, le⟩ := study_simulate down learn related
      (add cost (fees h)) fold (down (Cost.le_add_left z u) (checks _ _ _ check))
    refine ⟨r', z', fold', fun i x => ?_⟩
    obtain ⟨s₁, u₁, run, check, children⟩ := calls i x
    obtain ⟨s₂, u₂, run', rel', le'⟩ :=
      call rel run (down (Cost.le_add_right z u₁) (checks _ _ _ check))
    have total := add le le'
    exact ⟨s₂, u₂, run', limits _ _ total check, fun j => ih i j rel' total (children j)⟩

/-- Replace lessons by fixed blocks and carry each public offer across.
Charge comparisons must preserve limits and the peak bound. -/
theorem pass_transport_blocks (inputs : ∀ t, Nonempty (I t))
    {H q b} {L : Limit I} {B : Cost → Prop} {K : Cost → Cost → Prop}
    {R : S₁ → S₂ → Prop} {f : V₁ → List V₂}
    (down : ∀ {x y}, x.le y → B y → B x)
    (checks : ∀ h l k, L h l k → (∀ a, b = some a → k.l ≤ a) → B k)
    (limits : Downward (fun h l k => L h l k ∧ ∀ a, b = some a → k.l ≤ a) K)
    (add : ∀ {x y z w}, K x y → K z w → K (x.add z) (y.add w))
    (learn : ∀ {s s' a r u k z}, R s s' → o₁.learn s a = some (r, u) →
      B u → K z k → ∃ r' z', Study o₂ (f a) s' z = some (r', z') ∧
        R r r' ∧ K z' (k.add u))
    (call : ∀ {s s' t method i r u}, R s s' → o₁.call s t method i = some (r, u) →
      B u → ∃ r' u', o₂.call s' t method i = some (r', u') ∧ R r r' ∧ K u' u)
    (initial : ∀ e, H e → R (o₁.init e) (o₂.init e))
    (zero : K Cost.zero Cost.zero)
    (offers : ∀ x, (∃ e, H e ∧ view e = x) → ∀ p, o₁.allowed x q p →
      (∀ e, H e → view e = x →
        PassNode o₁ (fun h l k => L h l k ∧ ∀ a, b = some a → k.l ≤ a)
          (o₁.fee x q p) q p [] (o₁.init e) Cost.zero [] ∧
        (∀ a, b = some a → Ready o₁ e a q p)) →
      let p' := Prescription.mapLessons f q p
      o₂.allowed x q p' ∧ (∀ h, K (o₂.fee x q p' h) (o₁.fee x q p h)) ∧
        ∀ e, H e → view e = x → ∀ a, b = some a → Ready o₂ e a q p')
    (pass : Pass o₁ H q L b) : Pass o₂ H q L b := by
  apply pass_of_offers (o₁ := o₁) (o₂ := o₂) _ pass
  intro x occupied p allowed plays
  obtain ⟨allowed', fees, ready⟩ := offers x occupied p allowed plays
  refine ⟨_, allowed', fun e he hx => ⟨?_, ready e he hx⟩⟩
  exact passNode_simulate inputs down (fun h l k hL => checks h l k hL.1 hL.2)
    limits add fees learn call (initial e he) zero (plays e he hx).1

private theorem uses_map (f : V₁ → V₂) (g : V₂ → V₁) (left : ∀ a, g (f a) = a)
    (right : ∀ a, f (g a) = a) (a : V₂) (q : Demand T) (p : Prescription V₁ M q) :
    Uses a q (Prescription.mapLessons (fun v => [f v]) q p) ↔ Uses (g a) q p := by
  induction q with
  | node n tags d child ih =>
    obtain ⟨as, methods, next⟩ := p
    have mem : a ∈ as.flatMap (fun v => [f v]) ↔ g a ∈ as := by
      simp only [List.mem_flatMap, List.mem_singleton]
      exact ⟨fun ⟨v, hv, eq⟩ => by rw [eq, left]; exact hv,
        fun hv => ⟨g a, hv, (right a).symm⟩⟩
    simp only [Prescription.mapLessons, Uses, mem, ih]

private theorem mapLessons_inverse (f : V₁ → V₂) (g : V₂ → V₁) (left : ∀ a, g (f a) = a)
    (q : Demand T) (p : Prescription V₁ M q) :
    Prescription.mapLessons (fun a => [g a]) q (Prescription.mapLessons (fun a => [f a]) q p) =
      p := by
  induction q with
  | node n tags d child ih =>
    obtain ⟨as, methods, next⟩ := p
    simp [Prescription.mapLessons, List.flatMap_assoc, left, ih]; rfl

structure Renaming (o₁ : Ops view V₁ S₁ I M) (o₂ : Ops view V₂ S₂ I M) where
  vertex : V₁ → V₂
  unvertex : V₂ → V₁
  vertex_left : ∀ a, unvertex (vertex a) = a
  vertex_right : ∀ a, vertex (unvertex a) = a
  state : S₁ → S₂
  unstate : S₂ → S₁
  state_left : ∀ s, unstate (state s) = s
  state_right : ∀ s, state (unstate s) = s
  init : ∀ e, o₂.init e = state (o₁.init e)
  front : ∀ s a, o₂.front (state s) (vertex a) ↔ o₁.front s a
  learn : ∀ s a, o₂.learn (state s) (vertex a) =
    (o₁.learn s a).map (fun (r, k) => (state r, k))
  call : ∀ s t f i, o₂.call (state s) t f i =
    (o₁.call s t f i).map (fun (r, k) => (state r, k))
  allowed : ∀ x q p,
    o₂.allowed x q (Prescription.mapLessons (fun a => [vertex a]) q p) ↔ o₁.allowed x q p
  fee : ∀ x q p h,
    o₂.fee x q (Prescription.mapLessons (fun a => [vertex a]) q p) h = o₁.fee x q p h

private def Renaming.reverse (r : Renaming o₁ o₂) : Renaming o₂ o₁ where
  vertex := r.unvertex
  unvertex := r.vertex
  vertex_left := r.vertex_right
  vertex_right := r.vertex_left
  state := r.unstate
  unstate := r.state
  state_left := r.state_right
  state_right := r.state_left
  init e := by rw [r.init, r.state_left]
  front s a := by
    have h := (r.front (r.unstate s) (r.unvertex a)).symm
    simpa only [r.state_right, r.vertex_right] using h
  learn s a := by
    have h := r.learn (r.unstate s) (r.unvertex a)
    rw [r.state_right, r.vertex_right] at h
    rw [h]
    cases o₁.learn (r.unstate s) (r.unvertex a) <;> simp [r.state_left]
  call s t f i := by
    have h := r.call (r.unstate s) t f i
    rw [r.state_right] at h
    rw [h]
    cases o₁.call (r.unstate s) t f i <;> simp [r.state_left]
  allowed x q p := by
    have h := (r.allowed x q (Prescription.mapLessons (fun a => [r.unvertex a]) q p)).symm
    rwa [mapLessons_inverse _ _ r.vertex_right] at h
  fee x q p h := by
    have eq := (r.fee x q (Prescription.mapLessons (fun a => [r.unvertex a]) q p) h).symm
    rwa [mapLessons_inverse _ _ r.vertex_right] at eq

private theorem Renaming.reach (r : Renaming o₁ o₂) {e b s} (h : Reach o₁ e b s) :
    Reach o₂ e b (r.state s) := by
  induction h with
  | start => rw [← r.init]; exact .start
  | step _ peak action ih =>
    apply Reach.step ih peak
    rcases action with ⟨a, front, learn⟩ | ⟨t, f, i, call⟩
    · exact .inl ⟨r.vertex a, (r.front _ _).mpr front, by rw [r.learn, learn]; rfl⟩
    · exact .inr ⟨t, f, i, by rw [r.call, call]; rfl⟩

private theorem Renaming.passNode (r : Renaming o₁ o₂) {L c q p h s k log}
    (pass : PassNode o₁ L c q p h s k log) :
    PassNode o₂ L c q (Prescription.mapLessons (fun a => [r.vertex a]) q p) h (r.state s) k log := by
  induction q generalizing h s k log with
  | node n tags d child ih =>
    obtain ⟨s₁, z, fold, calls⟩ := pass
    have mapped {as s k s₁ z} (fold : Study o₁ as s k = some (s₁, z)) :
        Study o₂ (as.flatMap (fun a => [r.vertex a])) (r.state s) k = some (r.state s₁, z) := by
      induction as generalizing s k with
      | nil => cases fold; rfl
      | cons a as ih =>
        rw [study_cons] at fold
        cases learned : o₁.learn s a with
        | none => simp [learned] at fold
        | some out =>
          rw [learned] at fold
          rw [List.flatMap_cons, List.singleton_append, study_cons, r.learn, learned]
          exact ih fold
    exact ⟨r.state s₁, z, mapped fold, fun i input => by
      obtain ⟨s₂, u, run, check, children⟩ := calls i input
      exact ⟨r.state s₂, u, by rw [r.call, run]; rfl, check, fun j => ih i j (children j)⟩⟩

private theorem Renaming.pass (r : Renaming o₁ o₂) {H q L b}
    (pass : Pass o₁ H q L b) : Pass o₂ H q L b := by
  apply pass_of_offers (o₁ := o₁) (o₂ := o₂) _ pass
  intro x _ p allowed run
  refine ⟨_, (r.allowed x q p).mpr allowed, fun e he hx => ?_⟩
  obtain ⟨node, ready⟩ := run e he hx
  constructor
  · rw [funext (r.fee x q p), r.init]
    exact r.passNode node
  · intro bound hb a used s reach front
    have use := (uses_map r.vertex r.unvertex r.vertex_left r.vertex_right a q p).mp used
    have front' : o₁.front (r.unstate s) (r.unvertex a) := by
      apply (r.front _ _).mp
      rwa [r.state_right, r.vertex_right]
    obtain ⟨s', k, learned, peak⟩ :=
      ready bound hb _ use _ (r.reverse.reach reach) front'
    refine ⟨r.state s', k, ?_, peak⟩
    have eq := r.learn (r.unstate s) (r.unvertex a)
    change o₁.learn (r.unstate s) (r.unvertex a) = some (s', k) at learned
    rw [r.state_right, r.vertex_right, learned] at eq
    exact eq

theorem pass_bijection_equiv (r : Renaming o₁ o₂) {H q L b} :
    Pass o₁ H q L b ↔ Pass o₂ H q L b :=
  ⟨r.pass, r.reverse.pass⟩

theorem pass_bijection_tie (r : Renaming o₁ o₂) (H : Q → E → Prop) (q : Q → Demand T)
    (L : Q → Limit I) (b : Q → Option NQ) :
    let p₁ := fun t => Pass o₁ (H t) (q t) (L t) (b t)
    let p₂ := fun t => Pass o₂ (H t) (q t) (L t) (b t)
    p₁ ≽ p₂ ∧ p₂ ≽ p₁ :=
  dominates_antisymm_iff.mpr (fun _ => pass_bijection_equiv r)

end Transport

namespace Controls

local instance (a b : NQ) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.val ≤ b.val))

private def nq (r : Rat) (h : 0 ≤ r := by decide) : NQ := ⟨r, h⟩
private def lesson (p l : NQ) : Cost := { Cost.zero with p, l }
private def execution : Cost := { Cost.zero with u := nq 1 }
private def unrestricted : Limit (fun _ : T => Unit) := fun _ _ _ => True
private def allStarts (_ : E) := True
private def oneTag (t : T) : Demand T := .node 0 (fun _ => t) (fun _ => 0) (fun _ j => j.elim0)
private def onePlan (as : List V) (t : T) : Prescription V (fun _ => Unit) (oneTag t) :=
  (as, fun _ => (), fun _ j => j.elim0)

private theorem singleNode {view : E → X} (o : Ops view V S (fun _ : T => Unit) (fun _ => Unit))
    {L : Limit (fun _ : T => Unit)} {c h s k log t as r z r' u}
    (fold : Study o as s (k.add (c h)) = some (r, z))
    (run : o.call r t () () = some (r', u))
    (check : L h (log ++ [⟨t, ()⟩]) (z.add u)) :
    PassNode o L c (oneTag t) (onePlan as t) h s k log := by
  exact ⟨r, z, fold, fun _ _ => ⟨r', u, run, check, fun j => j.elim0⟩⟩

namespace G

inductive Vertex | U | V | W deriving DecidableEq

structure State where
  u : Bool
  v : Bool
  w : Bool
deriving DecidableEq

private def entry : State := ⟨false, false, false⟩
private def has (s : State) : Vertex → Bool
  | .U => s.u
  | .V => s.v
  | .W => s.w

private def gate (ordered : Bool) (s : State) (a : Vertex) : Bool :=
  !has s a && (if a = .V then !ordered || s.u else true)

private def acquire (s : State) : Vertex → State
  | .U => { s with u := true }
  | .V => { s with v := true }
  | .W => { s with w := true }

private def peak (s : State) : Vertex → NQ
  | .U => nq (Rat.mk' 21 2)
  | .V => if s.u then (if s.w then nq (Rat.mk' 111 10) else nq (Rat.mk' 169 16))
          else nq (Rat.mk' 151 8)
  | .W => nq 20

private def bill (s : State) (a : Vertex) := lesson (nq 1) (peak s a)

private def ops (ordered : Bool) : Ops (id : Unit → Unit) Vertex State
    (fun _ : Vertex => Unit) (fun _ => Unit) where
  init _ := entry
  front s a := gate ordered s a = true
  learn s a := if gate ordered s a then some (acquire s a, bill s a) else none
  learn_front s a r k h := by
    change (if gate ordered s a then _ else _) = _ at h
    split at h
    · assumption
    · contradiction
  call s t _ _ := if has s t then some (s, execution) else none
  allowed _ _ _ := True
  fee _ _ _ _ := Cost.zero

def Ordered := ops true
def Independent := ops false
def eleven := nq 11

private theorem learn_eq {ordered s a r k} (h : (ops ordered).learn s a = some (r, k)) :
    gate ordered s a = true ∧ acquire s a = r ∧ bill s a = k := by
  by_cases hg : gate ordered s a = true
  · simpa [ops, hg] using h
  · simp [ops, hg] at h

private theorem call_eq {ordered s t f i r k} (h : (ops ordered).call s t f i = some (r, k)) :
    has s t = true ∧ s = r ∧ execution = k := by
  by_cases hg : has s t = true
  · simpa [ops, hg] using h
  · simp [ops, hg] at h

private theorem reach_noW {ordered e s} (reached : Reach (ops ordered) e eleven s) :
    s.w = false := by
  induction reached with
  | start => rfl
  | step _ fit action ih =>
    rcases action with ⟨a, _, learn⟩ | ⟨t, f, i, call⟩
    · obtain ⟨_, rfl, rfl⟩ := learn_eq learn
      cases a
      · exact ih
      · exact ih
      · exact False.elim ((by decide : ¬ (nq 20 ≤ eleven)) fit)
    · obtain ⟨_, rfl, _⟩ := call_eq call
      exact ih

private theorem ordered_ready {e q p} (noW : ¬ Uses .W q p) :
    Ready Ordered e eleven q p := by
  intro a used s reached front
  have hw := reach_noW reached
  change gate true s a = true at front
  refine ⟨acquire s a, bill s a, by simp [Ordered, ops, front], ?_⟩
  cases a with
  | U => exact (by decide : nq (Rat.mk' 21 2) ≤ eleven)
  | V =>
    have hu : s.u = true := by cases hu : s.u <;> simp_all [gate, has]
    change peak s .V ≤ eleven
    simp only [peak, hw, hu, Bool.false_eq_true, ite_false, ite_true]
    decide
  | W => exact False.elim (noW used)

private theorem entry_forbids {a q p} (openAtEntry : gate false entry a = true)
    (high : ¬ peak entry a ≤ eleven) (ready : Ready Independent () eleven q p) :
    ¬ Uses a q p := by
  intro used
  obtain ⟨r, k, learn, fit⟩ := ready a used entry .start openAtEntry
  obtain ⟨_, _, rfl⟩ := learn_eq learn
  exact high fit

theorem hard11_inclusion (q : Demand Vertex) (L : Limit (fun _ : Vertex => Unit))
    (pass : Pass Independent allStarts q L (some eleven)) :
    Pass Ordered allStarts q L (some eleven) := by
  apply pass_transport_blocks (o₁ := Independent) (o₂ := Ordered)
    (fun _ => ⟨()⟩) (B := fun k => k.l ≤ eleven) (R := Eq)
    (f := fun a => [a]) (K := Eq)
    (fun le peak => Rat.le_trans le.2.1 peak)
    (fun _ _ _ _ peak => peak eleven rfl)
    (by intro _ _ _ _ eq check; cases eq; exact check)
    (by intro _ _ _ _ eq eq'; cases eq; cases eq'; rfl)
    ?_ ?_ (fun _ _ => rfl) rfl ?_ pass
  · intro s s' a r u k z eq learn fit le
    subst s'
    subst z
    obtain ⟨front, rfl, rfl⟩ := learn_eq learn
    have permitted : gate true s a = true := by
      cases a with
      | U => exact front
      | W => exact front
      | V =>
        cases hu : s.u
        · exact False.elim ((by decide : ¬ nq (Rat.mk' 151 8) ≤ eleven)
            (by simpa [bill, lesson, peak, hu] using fit))
        · simpa [gate, hu] using front
    exact ⟨_, _, by rw [study_cons]; simp [Ordered, ops, permitted, study_nil], rfl, rfl⟩
  · intro s s' t f i r u eq run _
    subst s'
    exact ⟨r, u, run, rfl, rfl⟩
  · intro x _ p _ plays
    refine ⟨trivial, fun _ => rfl, fun e he hx b eq => ?_⟩
    cases eq
    cases e
    rw [mapLessons_singleton]
    exact ordered_ready
      (entry_forbids (a := .W) (by decide) (by decide) ((plays () he hx).2 eleven rfl))

theorem capstone_interference :
    let afterU := acquire entry .U
    let afterUW := acquire afterU .W
    Reach Ordered () (nq 20) afterUW ∧ peak afterU .V = nq (Rat.mk' 169 16) ∧
      Ordered.learn afterUW .V = some (acquire afterUW .V, lesson (nq 1) (nq (Rat.mk' 111 10))) ∧
      ¬ nq (Rat.mk' 111 10) ≤ eleven ∧ ¬ Reach Ordered () eleven afterUW := by
  refine ⟨?_, rfl, rfl, by decide, fun reached => ?_⟩
  · have u : Reach Ordered () (nq 20) (acquire entry .U) :=
      .step .start (by decide : nq (Rat.mk' 21 2) ≤ nq 20)
        (.inl ⟨.U, rfl, rfl⟩)
    exact .step u (by decide : nq 20 ≤ nq 20) (.inl ⟨.W, rfl, rfl⟩)
  · have hw := reach_noW reached
    contradiction

private def workOne : Limit (fun _ : Vertex => Unit) := fun _ _ k => k.p ≤ nq 1
private def vTest := oneTag Vertex.V

theorem independent_ordinaryV : Pass Independent allStarts vTest workOne none := by
  intro x _
  refine ⟨onePlan [.V] .V, trivial, fun e _ _ => ⟨?_, by simp⟩⟩
  exact singleNode Independent (r := acquire entry .V) (z := bill entry .V)
    (r' := acquire entry .V) (u := execution)
    (by
      change Study Independent [.V] entry (Cost.zero.add Cost.zero) = _
      rw [Cost.zero_add, study_cons]
      change some (acquire entry .V, Cost.zero.add (bill entry .V)) = _
      rw [Cost.zero_add]) rfl ⟨by change (1 : Rat) + 0 ≤ 1; decide +kernel, by simp⟩

theorem ordered_qualifiedV : Pass Ordered allStarts vTest unrestricted (some eleven) := by
  intro x _
  refine ⟨onePlan [.U, .V] .V, trivial, fun e _ _ => ⟨?_, ?_⟩⟩
  · let ready := acquire (acquire entry .U) .V
    exact singleNode Ordered (r := ready) (z := (bill entry .U).add (bill (acquire entry .U) .V))
      (r' := ready) (u := execution)
      (by
        change Study Ordered [.U, .V] entry (Cost.zero.add Cost.zero) = _
        rw [Cost.zero_add, study_cons]
        change Study Ordered [.V] (acquire entry .U) (Cost.zero.add (bill entry .U)) = _
        rw [Cost.zero_add]
        rfl) rfl ⟨trivial, fun _ eq => by cases eq; decide⟩
  · intro a eq
    cases eq
    apply ordered_ready
    change ¬ (Vertex.W ∈ [.U, .V] ∨ ∃ (_ : Fin 1) (_ : Fin 0), _)
    rintro (mem | ⟨_, j, _⟩)
    · exact (by decide : Vertex.W ∉ [.U, .V]) mem
    · exact j.elim0

private theorem study_withoutV {ordered as s k r z} (absent : Vertex.V ∉ as)
    (initial : s.v = false) (fold : Study (ops ordered) as s k = some (r, z)) : r.v = false := by
  induction as generalizing s k with
  | nil => cases fold; exact initial
  | cons a as ih =>
    rw [study_cons] at fold
    cases learned : (ops ordered).learn s a with
    | none => simp [learned] at fold
    | some out =>
      obtain ⟨r₁, u₁⟩ := out
      rw [learned] at fold
      obtain ⟨_, rfl, _⟩ := learn_eq learned
      apply ih (fun h => absent (List.mem_cons_of_mem _ h)) _ fold
      cases a with
      | U => exact initial
      | V => exact False.elim (absent (List.mem_cons_self ..))
      | W => exact initial

theorem independent_fails_qualifiedV :
    ¬ Pass Independent allStarts vTest unrestricted (some eleven) := by
  intro pass
  obtain ⟨p, _, plays⟩ := pass () ⟨(), trivial, rfl⟩
  obtain ⟨⟨r, z, fold, calls⟩, ready⟩ := plays () trivial rfl
  obtain ⟨r', u, call, _, _⟩ := calls 0 ()
  have absent := entry_forbids (a := .V) (by decide) (by decide) (ready eleven rfl)
  have noLesson : Vertex.V ∉ p.1 := fun h => absent (Or.inl h)
  have missing := study_withoutV noLesson rfl fold
  have present := (call_eq call).1
  rw [show has r .V = r.v from rfl, missing] at present
  contradiction

theorem ordered_fails_ordinaryV : ¬ Pass Ordered allStarts vTest workOne none := by
  intro pass
  obtain ⟨p, _, plays⟩ := pass () ⟨(), trivial, rfl⟩
  obtain ⟨⟨r, z, fold, calls⟩, _⟩ := plays () trivial rfl
  obtain ⟨r', u, call, check, _⟩ := calls 0 ()
  have cheap : z.p ≤ nq 1 := Rat.le_trans (Cost.le_add_left z u).1 check.1
  have ready : r.v = true := (call_eq call).1
  change Study Ordered p.1 entry (Cost.zero.add Cost.zero) = some (r, z) at fold
  rw [Cost.zero_add] at fold
  generalize h : p.1 = as at fold
  cases as with
  | nil =>
    cases fold
    contradiction
  | cons a as =>
    rw [study_cons] at fold
    cases first : Ordered.learn entry a with
    | none => simp [first] at fold
    | some out =>
      obtain ⟨r₁, u₁⟩ := out
      rw [first] at fold
      obtain ⟨front, rfl, rfl⟩ := learn_eq first
      cases as with
      | nil =>
        cases fold
        cases a <;> contradiction
      | cons b bs =>
        change Study Ordered (b :: bs) (acquire entry a) (Cost.zero.add (bill entry a)) =
          some (r, z) at fold
        rw [Cost.zero_add, study_cons] at fold
        cases second : Ordered.learn (acquire entry a) b with
        | none => simp [second] at fold
        | some out =>
          obtain ⟨r₂, u₂⟩ := out
          rw [second] at fold
          obtain ⟨_, rfl, rfl⟩ := learn_eq second
          have expensive := (study_le Ordered fold).1
          change (1 : Rat) + 1 ≤ z.p.val at expensive
          rw [show (1 : Rat) + 1 = 2 by decide +kernel] at expensive
          exact (by decide : ¬ nq 2 ≤ nq 1) (Rat.le_trans expensive cheap)

abbrev BroadTest := Demand Vertex × Limit (fun _ : Vertex => Unit) × Option NQ
abbrev HardTest := Demand Vertex × Limit (fun _ : Vertex => Unit)

theorem broad_incomparable :
    let indep := fun t : BroadTest => Pass Independent allStarts t.1 t.2.1 t.2.2
    let ordered := fun t : BroadTest => Pass Ordered allStarts t.1 t.2.1 t.2.2
    (∃ t, indep t ∧ ¬ ordered t) ∧ (∃ t, ordered t ∧ ¬ indep t) :=
  ⟨⟨(vTest, workOne, none), independent_ordinaryV, ordered_fails_ordinaryV⟩,
   ⟨(vTest, unrestricted, some eleven), ordered_qualifiedV, independent_fails_qualifiedV⟩⟩

theorem hard11_strict :
    (fun t : HardTest => Pass Ordered allStarts t.1 t.2 (some eleven)) ≻
    (fun t : HardTest => Pass Independent allStarts t.1 t.2 (some eleven)) :=
  ⟨fun t => hard11_inclusion t.1 t.2,
    (vTest, unrestricted), ordered_qualifiedV, independent_fails_qualifiedV⟩

end G

namespace Splitting

private def large := lesson (nq 1000) (nq 1000)
private def small := lesson (nq 1) (nq 1)

def Monolith : Ops (id : Unit → Unit) Unit Bool (fun _ : Unit => Unit) (fun _ => Unit) where
  init _ := false
  front s _ := s = false
  learn s _ := if s then none else some (true, large)
  learn_front s _ _ _ h := by cases s <;> simp_all
  call s _ _ _ := if s then some (s, execution) else none
  allowed _ _ _ := True
  fee _ _ _ _ := Cost.zero

inductive Vertex | A | B deriving DecidableEq
inductive Stage | entry | afterA | afterB

private def splitLearn : Stage → Vertex → Option (Stage × Cost)
  | .entry, .A => some (.afterA, small)
  | .afterA, .B => some (.afterB, small)
  | _, _ => none

def Split : Ops (id : Unit → Unit) Vertex Stage (fun _ : Unit => Unit) (fun _ => Unit) where
  init _ := .entry
  front s a := ∃ out, splitLearn s a = some out
  learn := splitLearn
  learn_front _ _ _ _ h := ⟨_, h⟩
  call s _ _ _ := match s with
    | .afterB => some (s, execution)
    | _ => none
  allowed _ _ _ := True
  fee _ _ _ _ := Cost.zero

private def test := oneTag ()
private def paidLarge := large.add execution
private def paidSplit := (small.add small).add execution

private theorem mono_cost {L b} (pass : Pass Monolith allStarts test L b) :
    L [] [⟨(), ()⟩] paidLarge := by
  obtain ⟨p, _, plays⟩ := pass () ⟨(), trivial, rfl⟩
  obtain ⟨⟨r, z, fold, calls⟩, _⟩ := plays () trivial rfl
  obtain ⟨r', u, run, check, _⟩ := calls 0 ()
  change Study Monolith p.1 false (Cost.zero.add Cost.zero) = some (r, z) at fold
  rw [Cost.zero_add] at fold
  cases as : p.1 with
  | nil =>
    rw [as, study_nil] at fold
    cases fold
    contradiction
  | cons a tail =>
    rw [as, study_cons] at fold
    change Study Monolith tail true (Cost.zero.add large) = some (r, z) at fold
    rw [Cost.zero_add] at fold
    cases tail with
    | nil =>
      cases fold
      change some (true, execution) = some (r', u) at run
      cases run
      exact check.1
    | cons =>
      rw [study_cons] at fold
      contradiction

private theorem split_pass {L b}
    (limit : L [] [⟨(), ()⟩] paidSplit) (fits : ∀ a, b = some a → (nq 1) ≤ a) :
    Pass Split allStarts test L b := by
  intro x _
  refine ⟨onePlan [.A, .B] (), trivial, fun e _ _ => ⟨?_, ?_⟩⟩
  · refine singleNode Split (r := .afterB) (z := small.add small)
      (r' := .afterB) (u := execution) ?_ rfl ⟨limit, ?_⟩
    · change Study Split [.A, .B] Stage.entry (Cost.zero.add Cost.zero) = _
      rw [Cost.zero_add, study_cons]
      change Study Split [.B] Stage.afterA (Cost.zero.add small) = _
      rw [Cost.zero_add]
      rfl
    · intro a eq
      exact Rat.le_trans (by decide +kernel : paidSplit.l ≤ nq 1) (fits a eq)
  · intro a eq v _ s _ ⟨out, learned⟩
    cases s <;> cases v <;> cases learned
    all_goals exact ⟨_, small, rfl, fits a eq⟩

private theorem split_uses (q : Demand Unit) (p : Prescription Unit (fun _ => Unit) q)
    (v : Vertex) (used : Uses v q (Prescription.mapLessons (fun () => [.A, .B]) q p)) :
    Uses () q p := by
  induction q with
  | node n tags d child ih =>
    rcases used with mem | ⟨i, j, next⟩
    · obtain ⟨a, ha, _⟩ := List.mem_flatMap.mp mem
      cases a
      exact .inl ha
    · exact .inr ⟨i, j, ih i j _ next⟩

theorem split_inclusion {q : Demand Unit} {L b} (down : Downward L)
    (pass : Pass Monolith allStarts q L b) : Pass Split allStarts q L b := by
  apply pass_transport_blocks (o₁ := Monolith) (o₂ := Split)
    (fun _ => ⟨()⟩) (B := fun _ => True) (K := Cost.le)
    (R := fun s s' => s' = if s then Stage.afterB else Stage.entry)
    (f := fun () => [.A, .B])
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (by intro h l k k' le check; exact ⟨down h l le check.1, fun a eq => Rat.le_trans le.2.1 (check.2 a eq)⟩)
    Cost.add_le_add ?_ ?_ (fun _ _ => rfl) (Cost.le_refl _) ?_ pass
  · intro s s' a r u k z related learn _ le
    cases s with
    | true => contradiction
    | false =>
      cases related
      change some (true, large) = some (r, u) at learn
      cases learn
      refine ⟨.afterB, (z.add small).add small, rfl, rfl, ?_⟩
      rw [Cost.add_assoc]
      exact Cost.add_le_add le (by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · intro s s' t method i r u related run _
    cases s with
    | false => contradiction
    | true =>
      cases related
      change some (true, execution) = some (r, u) at run
      cases run
      exact ⟨.afterB, execution, rfl, rfl, Cost.le_refl _⟩
  · intro x _ p _ plays
    refine ⟨trivial, fun _ => Cost.le_refl _, fun e he hx a eq v used s _ ⟨out, learned⟩ => ?_⟩
    obtain ⟨_, k, learn, peak⟩ :=
      (plays e he hx).2 a eq () (split_uses q p v used) false .start rfl
    change some (true, large) = some (_, k) at learn
    cases learn
    have fits := Rat.le_trans (by decide : nq 1 ≤ nq 1000) peak
    cases s <;> cases v <;> cases learned
    all_goals exact ⟨_, small, rfl, fits⟩

private def workTwo : Limit (fun _ : Unit => Unit) := fun _ _ k => k.p ≤ nq 2
private theorem workTwo_down : Downward workTwo := by
  intro _ _ _ _ h check
  exact Rat.le_trans h.1 check

theorem split_separates (b : Option NQ) (fits : ∀ a, b = some a → nq 1 ≤ a) :
    Pass Split allStarts test workTwo b ∧ ¬ Pass Monolith allStarts test workTwo b :=
  ⟨split_pass (by change paidSplit.p ≤ nq 2; decide +kernel) fits,
   fun pass => (by decide +kernel : ¬ paidLarge.p ≤ nq 2) (mono_cost pass)⟩

abbrev Test := Demand Unit × {L : Limit (fun _ : Unit => Unit) // Downward L} × Option NQ

theorem split_strict :
    (fun t : Test => Pass Split allStarts t.1 t.2.1.val t.2.2) ≻
    (fun t : Test => Pass Monolith allStarts t.1 t.2.1.val t.2.2) :=
  ⟨fun t => split_inclusion t.2.1.property, (test, ⟨workTwo, workTwo_down⟩, none),
   split_separates none (by simp)⟩

end Splitting

namespace DisjointViews

structure State where
  baseline : Bool
  studied : Bool

private def price (s : State) := lesson (nq 1) (if s.baseline then nq 10 else nq 1)

def ops (view : Bool → X) : Ops view Unit State (fun _ : Unit => Unit) (fun _ => Bool) where
  init e := ⟨e, false⟩
  front s _ := s.studied = false
  learn s _ := if s.studied = false then some ({ s with studied := true }, price s) else none
  learn_front s _ _ _ h := by
    change (if s.studied = false then _ else _) = _ at h
    split at h
    · assumption
    · contradiction
  call s _ learned _ :=
    if learned then
      if s.studied then some (s, execution) else none
    else
      if s.baseline then some (s, Cost.zero) else none
  allowed _ _ _ := True
  fee _ _ _ _ := Cost.zero

private def test := oneTag ()
private def plan (as : List Unit) (learned : Bool) :
    Prescription Unit (fun _ => Bool) test :=
  (as, fun _ => learned, fun _ j => j.elim0)

private theorem novice_noCredit {view : Bool → X} {s b} (reached : Reach (ops view) false b s) :
    s.baseline = false := by
  induction reached with
  | start => rfl
  | @step s r k _ _ action ih =>
    rcases action with ⟨a, _, learn⟩ | ⟨t, f, i, call⟩
    · simp only [ops] at learn
      split at learn
      · cases learn
        exact ih
      · contradiction
    · cases f <;> simp only [ops, Bool.false_eq_true, ite_false, ite_true] at call
      all_goals split at call <;> first | (cases call; exact ih) | contradiction

theorem distinct_views_pass : Pass (ops (id : Bool → Bool)) allStarts test unrestricted (some (nq 1)) := by
  apply (pass_iff_view_fibers _).mpr
  intro x _ y ⟨e, ⟨_, ex⟩, ey⟩
  have eq : y = x := ey.symm.trans ex
  subst y
  cases x with
  | false =>
    refine ⟨plan [()] true, trivial, ?_⟩
    intro e he _
    have he' : e = false := he.2
    subst e
    constructor
    · refine ⟨⟨false, true⟩, price ⟨false, false⟩, ?_, fun _ _ => ?_⟩
      · change Study (ops id) [()] ⟨false, false⟩ (Cost.zero.add Cost.zero) = _
        rw [Cost.zero_add, study_cons]
        change some ((⟨false, true⟩ : State), Cost.zero.add (price ⟨false, false⟩)) = _
        rw [Cost.zero_add]
      · exact ⟨⟨false, true⟩, execution, rfl, ⟨trivial, fun _ eq => by cases eq; decide +kernel⟩,
          fun j => j.elim0⟩
    · intro a eq v _ s reached front
      cases eq
      have h := novice_noCredit reached
      exact ⟨{ s with studied := true }, price s, by simp [ops, show s.studied = false from front],
        by change (if s.baseline then nq 10 else nq 1) ≤ nq 1; simp [h]⟩
  | true =>
    refine ⟨plan [] false, trivial, ?_⟩
    intro e he _
    have he' : e = true := he.2
    subst e
    constructor
    · refine ⟨⟨true, false⟩, Cost.zero, ?_, fun _ _ => ?_⟩
      · change some ((⟨true, false⟩ : State), Cost.zero.add Cost.zero) = _
        rw [Cost.zero_add]
      · exact ⟨⟨true, false⟩, Cost.zero, rfl, ⟨trivial, fun _ eq => by cases eq; decide +kernel⟩,
          fun j => j.elim0⟩
    · intro a _ v used
      rcases used with mem | ⟨_, j, _⟩
      · cases mem
      · exact j.elim0

theorem shared_view_fails (L : Limit (fun _ : Unit => Unit)) :
    ¬ Pass (ops (fun _ => ())) allStarts test L (some (nq 1)) := by
  intro pass
  obtain ⟨p, _, plays⟩ := pass () ⟨false, trivial, rfl⟩
  cases as : p.1 with
  | nil =>
    obtain ⟨⟨r, z, fold, calls⟩, _⟩ := plays false trivial rfl
    change Study (ops (fun _ => ())) p.1 ⟨false, false⟩ (Cost.zero.add Cost.zero) = _ at fold
    rw [as, study_nil] at fold
    cases fold
    obtain ⟨_, _, call, _⟩ := calls 0 ()
    cases f : p.2.1 0 <;> simp [ops, f] at call
  | cons a tail =>
    obtain ⟨⟨r, z, fold, calls⟩, _⟩ := plays true trivial rfl
    obtain ⟨_, u, _, check, _⟩ := calls 0 ()
    change Study (ops (fun _ => ())) p.1 ⟨true, false⟩ (Cost.zero.add Cost.zero) = _ at fold
    rw [as, Cost.zero_add, study_cons] at fold
    change Study (ops (fun _ => ())) tail ⟨true, true⟩ (Cost.zero.add (price ⟨true, false⟩)) = _ at fold
    rw [Cost.zero_add] at fold
    have spent : nq 10 ≤ z.l := (study_le _ fold).2.1
    exact (by decide : ¬ nq 10 ≤ nq 1)
      (Rat.le_trans spent (Rat.le_trans (Cost.le_add_left z u).2.1 (check.2 _ rfl)))

end DisjointViews
end Controls
end Comparison
