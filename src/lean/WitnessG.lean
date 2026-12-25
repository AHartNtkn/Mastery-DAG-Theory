import I9

/-! Regression against scripts/verify_i9.py, witness G. Both methods
compute adjacent XORs. GV first copies the input down one row, then calls GU.
The teaching order is a separate proposal. All credit is recomputed. -/
namespace I9.WitnessG

abbrev Bits := Nat × Nat × Nat

def adjacent : Mastery.Task Bits (Nat × Nat) :=
  fun (a,b,c) output => output = ((a + b) % 2, (b + c) % 2)

instance (x : Bits) (out : Nat × Nat) : Decidable (adjacent x out) := by
  unfold adjacent
  infer_instance

def layout (y : Nat) : Layout Bits (Nat × Nat) where
  print := fun (a,b,c) => ⟨[((0,0),a), ((1,0),b), ((2,0),c)], 3, y+1⟩
  read := fun paper => do
    let a ← paper.lookup (1, Int.ofNat y)
    let b ← paper.lookup (2, Int.ofNat y)
    return (a,b)

def requests (count : Nat) : List (NameId × Question) :=
  let gu : List Bits := [(0,0,0), (1,1,1), (0,1,1), (1,0,0)]
  let gv : List Bits := [(0,1,0), (1,0,1)]
  (gu.take count).map (fun x => (0, questionFor adjacent (layout 1) x)) ++
    gv.map (fun x => (1, questionFor adjacent (layout 2) x))

def library : Library :=
  let table := [[0,0,0], [0,1,1], [1,0,1], [1,1,0]].map (List.map some)
  let step := Op.infer table [(0,0),(1,0),(1,1)] 2
  let sweep := Op.walk (1,0) ⟨.blank (2,0), true⟩ [step] []
  let copy := Op.walk (1,0) ⟨.frame (1,0), false⟩ [.copy (0,0) (0,1)] []
  [(0,[sweep]), (1,[copy, .atOffset (0,1) [.call 0]])]

def trial (prices : Prices) (count : Nat) (edges : List Edge) :=
  verify {requests := requests count, prices} ⟨library, [0,1], edges⟩

def active : Prices := { c := 11, gamma := 100 }

def matchesTrial (result : Option (Base × Verdict)) (ticks breadth : Nat)
    (gv score : Lean.Rat) : Bool :=
  match result with
  | none => false
  | some (base,v) =>
    base.length == 28 && base.ticks == ticks && base.area == 12 &&
      v.breadth == breadth && v.peaks == [(0,21/2), (1,gv)] && v.objective == score

#guard matchesTrial (trial active 4 []) 212 8 (151/8) (2099/2)
#guard matchesTrial (trial active 4 [(0,1)]) 212 8 (169/16) 263
#guard (trial active 4 [(1,0)]).isNone
#guard matchesTrial (trial {} 4 []) 212 8 (151/8) 262
#guard matchesTrial (trial {} 4 [(0,1)]) 212 8 (169/16) 263
-- Withhold two GU exercises. The sweep still transfers, but two facts stay cold.
#guard matchesTrial (trial {} 2 [(0,1)]) 158 6 (197/16) 207

-- Now only GV is required. GU's exercises come from calls on intermediate
-- paper. Using GU in the program does not force us to teach it separately.
def optionalTrial (vertices : List NameId) (edges : List Edge) :=
  let inputs : List Bits := [(0,1,0), (1,0,1), (0,0,0), (1,1,1)]
  let qs := inputs.map (fun x => (1, questionFor adjacent (layout 2) x))
  verify {requests := qs} ⟨library, vertices, edges⟩

#guard (optionalTrial [1] []).any fun pair =>
  let b := pair.1
  let v := pair.2
  b.length == 29 && b.ticks == 208 && b.area == 12 &&
  v.breadth == 5 && v.objective == 255 && v.peaks == [(1,151/8)]
#guard (optionalTrial [0,1] [(0,1)]).any fun pair =>
  let b := pair.1
  let v := pair.2
  b.length == 29 && b.ticks == 208 && b.area == 12 &&
  v.breadth == 10 && v.objective == 262 && v.peaks == [(0,21/2),(1,169/16)]
#guard (optionalTrial [0,1] []).isNone

end I9.WitnessG
