import I9.Rows
import Lean.Data.Rat

/-! Draft I9 teaching-order judgment for a fixed procedure library.
The input rows are the results of demonstration and matching. Preparation
changes the charge for matched work, never the execution or the answers.
All prices and results use the exact rational arithmetic bundled with Lean. -/

namespace I9
open Lean (Rat mkRat)

structure Base where
  length : Nat
  ticks : Nat
  area : Nat
  deriving Repr

structure Prices where
  b : Rat := 1
  t : Rat := 1
  p : Rat := 1
  s : Rat := 1
  e : Rat := 1
  alpha : Rat := 1
  gamma : Rat := 1
  H : Rat := 500
  c : Rat := 500
  rho : Rat := 1 / 8
  deriving Repr

def Prices.valid (q : Prices) : Bool :=
  [q.b, q.t, q.p, q.s, q.e, q.alpha, q.gamma, q.rho].all (fun x => 0 < x) &&
    q.rho < 1 && 0 ≤ q.H && 0 ≤ q.c

/-- Raw cost in units of 1/(8d) for discount n/d. Suppliers are alternatives,
so matching multiple mastered skills still buys only one discount. -/
def chargeCost (n d : Nat) (prior : List NameId) (a : Charge) : Nat :=
  a.weight * (if a.suppliers.any (fun v => decide (v ∈ prior)) then n else d)

def rowCost (n d : Nat) (prior : List NameId) (row : Row) : Nat :=
  (row.map (chargeCost n d prior)).sum

/-- Includes the fixed unit of lesson load. -/
def scaledLoad (n d : Nat) (prior : List NameId) (rows : List Row) : Nat :=
  8 * d + rows.foldr (fun row worst => max (rowCost n d prior row) worst) 0

def load (rho : Rat) (prior : List NameId) (rows : List Row) : Rat :=
  mkRat (scaledLoad rho.num.toNat rho.den prior rows) (8 * rho.den)

private theorem charge_mono {n d : Nat} (discount : n ≤ d)
    {xs ys : List NameId} (sub : xs ⊆ ys) (a : Charge) :
    chargeCost n d ys a ≤ chargeCost n d xs a := by
  unfold chargeCost
  apply Nat.mul_le_mul_left
  split <;> split
  · exact Nat.le_refl _
  · exact discount
  · rename_i absent present
    obtain ⟨v, hv, found⟩ := List.any_eq_true.mp present
    exact (absent (List.any_eq_true.mpr ⟨v, hv, decide_eq_true (sub (of_decide_eq_true found))⟩)).elim
  · exact Nat.le_refl _

/-- Adding prior mastery cannot increase the hardest exercise's load.
Both sides use the same positive denominator 8d. -/
theorem scaledLoad_antitone {n d : Nat} (discount : n ≤ d)
    {xs ys : List NameId} (sub : xs ⊆ ys) (rows : List Row) :
    scaledLoad n d ys rows ≤ scaledLoad n d xs rows := by
  have hrow (row : Row) : rowCost n d ys row ≤ rowCost n d xs row := by
    induction row with
    | nil => exact Nat.le_refl _
    | cons a tail ih =>
      simp only [rowCost, List.map_cons, List.sum_cons] at ih ⊢
      exact Nat.add_le_add (charge_mono discount sub a) ih
  unfold scaledLoad
  apply Nat.add_le_add_left
  induction rows with
  | nil => exact Nat.le_refl _
  | cons row tail ih =>
    simp only [List.foldr_cons]
    exact Nat.max_le.mpr ⟨Nat.le_trans (hrow row) (Nat.le_max_left _ _),
      Nat.le_trans ih (Nat.le_max_right _ _)⟩

abbrev Edge := NameId × NameId

/-- Positive-length reachability. A self-pair detects a cycle. -/
def closure (vertices : List NameId) (edges : List Edge) : List Edge :=
  vertices.foldl (fun paths via =>
    let incoming := paths.filter (fun e => e.2 == via)
    let outgoing := paths.filter (fun e => e.1 == via)
    (paths ++ incoming.flatMap (fun a => outgoing.map (fun b => (a.1, b.2)))).eraseDups)
    edges

structure Verdict where
  objective : Rat
  breadth : Nat
  peaks : List (NameId × Rat)
  deriving Repr

private def units (n : Nat) : Rat := mkRat n 1

/-- Accept the submitted order or reject it. Roots must be taught, optional
lessons must prepare a root, and each direct edge must be a cover whose
individual withdrawal strictly raises the target's peak. -/
def judge (q : Prices) (base : Base) (roots : List NameId)
    (data : List (NameId × Lesson)) (vertices : List NameId) (covers : List Edge) :
    Option Verdict := do
  let vs := vertices.eraseDups
  let es := covers.eraseDups
  guard (q.valid && !roots.isEmpty && roots.all vs.contains)
  guard (es.all fun (u,v) => vs.contains u && vs.contains v)
  let paths := closure vs es
  let prior := fun v => vs.filter (fun u => paths.contains (u,v))
  let evaluated ← vs.mapM fun v => do
    let lesson ← data.lookup v
    guard (!lesson.rows.isEmpty && !paths.contains (v,v))
    guard (roots.contains v || roots.any fun r => paths.contains (v,r))
    let ancestors := prior v
    let peak := load q.rho ancestors lesson.rows
    guard (peak ≤ q.H)
    for (u, target) in es do
      if target == v then
        guard (!ancestors.any fun w => paths.contains (u,w))
        -- Withhold only u's credit. All other ancestors remain available.
        guard (peak < load q.rho (ancestors.erase u) lesson.rows)
    return (lesson.breadth, (v, peak))
  let breadth := (evaluated.map Prod.fst).sum
  let peaks := evaluated.map Prod.snd
  let penalty := peaks.foldl (fun total (_, x) => total + (if q.c < x then x - q.c else 0)) 0
  let objective := q.b * units base.length + q.t * units base.ticks + q.p * units base.area +
    q.s * units vs.length + q.e * units es.length + q.alpha * units breadth + q.gamma * penalty
  return ⟨objective, breadth, peaks⟩

end I9
