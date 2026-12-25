import Std

/-! I9 Rev 4 execution on statically validated inputs (paper.py).
Names and nonblank glyphs are numbered injectively. Tables are canonical.
The cost of executing a statement and the cold weight of its trace are distinct. -/
namespace I9

abbrev Point := Int × Int
abbrev Cell := Option Nat
abbrev Paper := List (Point × Nat)
abbrev TableRow := List Cell
abbrev Table := List TableRow
abbrev Fact := Table × TableRow
abbrev Site := List Nat

inductive Test where
  | blank (p : Point)
  | frame (p : Point)
  | literal (p : Point) (glyph : Nat)
  | equal (p q : Point)
  deriving BEq, Repr

structure Guard where
  test : Test
  polarity : Bool := true
  deriving BEq, Repr

inductive Op where
  | copy (src dst : Point)
  | put (glyph : Nat) (dst : Point)
  | infer (table : Table) (ports : List Point) (dst : Nat)
  | branch (g : Guard) (yes no : List Op)
  | atOffset (dir : Point) (body : List Op)
  | call (callee : Nat)
  | walk (dir : Point) (g : Guard) (steps final : List Op)
  deriving BEq, Repr

abbrev Library := List (Nat × List Op)

structure Limits where
  maxTicks : Nat := 2000
  maxFootprint : Nat := 1000
  maxInk : Nat := 1000
  deriving Repr

structure Question where
  ink : Paper
  width : Nat
  height : Nat
  /-- Predicate on final visible ink in coordinate order, closing over the question.
      Restrict to the specified answer region before applying a task predicate. -/
  accepts : Paper → Bool

structure Box where
  lo : Point
  hi : Point
  deriving BEq, Repr

def Box.area (b : Box) : Nat :=
  (b.hi.1 - b.lo.1 + 1).toNat * (b.hi.2 - b.lo.2 + 1).toNat

structure Start where
  paper : Paper
  origin : Point
  footprint : Box
  deriving BEq, Repr

inductive Token where
  | copy (src dst : Point)
  | put (glyph : Nat) (dst : Point)
  | infer (table : Table) (ports : List Point) (dst : Nat)
  | branch (g : Guard) (outcome : Bool)
  | out (dir : Point)
  | back (dir : Point)
  | call (structuralId : Nat)
  | advance (dir : Point)
  | iter (dir : Point) (g : Guard)
  | stop (dir : Point) (g : Guard) (outcome : Bool)
  | retreat (dir : Point)
  deriving BEq, Repr

inductive Detail where
  | none
  | value (v : Cell)
  | frame (b : Bool)
  | pair (x y : Cell)
  | location (p : Point)
  deriving BEq, Repr

structure Event where
  token : Token
  weight : Nat
  fact : Option Fact
  owner : Nat
  detail : Detail
  deriving BEq, Repr

structure Key where
  site : Site
  focus : Point
  frames : List (Point × Point)
  incoming : Bool
  paper : Paper
  deriving BEq, Repr

inductive Sample where
  | cell (p : Point) (v : Cell)
  | frame (p : Point) (b : Bool)
  deriving BEq, Repr

structure Visit where
  key : Key
  parent : Option Nat
  samples : List Sample := []
  deriving BEq, Repr

structure CallRecord where
  callee : Nat
  before : Start
  left : Nat
  right : Nat
  paper : Paper
  footprint : Box
  depth : Nat
  deriving BEq, Repr

structure Run where
  paper : Paper
  footprint : Box
  ticks : Nat := 1
  trace : List Event := []
  visits : List Visit := []
  calls : List CallRecord := []
  deriving BEq, Repr

/- Structural call tokens identify equal bodies even through chains of aliases.
Iterating from undistinguished calls resolves one dependency level per pass.
Acyclic libraries have depth at most their number of definitions. -/
mutual
private def relabel (ids : List (Nat × Nat)) : Op → Op
  | .call v => .call ((ids.lookup v).getD 0)
  | .atOffset d body => .atOffset d (relabelBody ids body)
  | .branch g yes no => .branch g (relabelBody ids yes) (relabelBody ids no)
  | .walk d g steps final => .walk d g (relabelBody ids steps) (relabelBody ids final)
  | other => other

private def relabelBody (ids : List (Nat × Nat)) : List Op → List Op
  | [] => []
  | op :: rest => relabel ids op :: relabelBody ids rest
end

private def structuralIds (lib : Library) : List (Nat × Nat) := Id.run do
  let mut ids := []
  for _ in [:lib.length] do
    let bodies := lib.map fun (_, body) => body.map (relabel ids)
    ids := lib.zipWith (fun (name, _) body => (name, bodies.indexOf body)) bodies
  return ids

private def shift (p d : Point) : Point := (p.1 + d.1, p.2 + d.2)

private structure Env where
  limits : Limits
  lib : Library
  ids : List (Nat × Nat)
  q : Question
  off : Option Key
  change : Option Sample

private structure State extends Run where
  committed : List Point := []

private abbrev Step := StateT State Option

private def touch (env : Env) (p : Point) : Step Unit := do
  let b := (← get).footprint
  let next : Box := ⟨(min p.1 b.lo.1, min p.2 b.lo.2), (max p.1 b.hi.1, max p.2 b.hi.2)⟩
  guard (next.area ≤ env.limits.maxFootprint)
  modify fun s => { s with footprint := next }

private def pay (env : Env) (amount : Nat) : Step Unit := do
  let ticks := (← get).ticks + amount
  guard (ticks ≤ env.limits.maxTicks)
  modify fun s => { s with ticks }

private def emit (owner : Nat) (token : Token) (weight : Nat)
    (detail : Detail := .none) (fact : Option Fact := none) : Step Unit :=
  modify fun s => { s with trace := s.trace ++ [⟨token, weight, fact, owner, detail⟩] }

private def observe (owner : Nat) (sample : Sample) : Step Unit :=
  modify fun s => { s with visits := s.visits.modify (fun v =>
    { v with samples := v.samples ++ [sample] }) owner }

private def readCell (env : Env) (owner : Nat) (p : Point) (source := true) : Step Cell := do
  touch env p
  let state ← get
  let value := state.paper.lookup p
  if source && !state.committed.contains p then observe owner (.cell p value)
  return value

private def writeCell (env : Env) (p : Point) (v : Cell) : Step Unit := do
  modify fun s => { s with committed := p :: s.committed }
  if let some value := v then
    guard ((← get).paper.length < env.limits.maxInk)
    modify fun s => { s with paper := (p, value) :: s.paper }

private def testGuard (env : Env) (owner : Nat) (focus : Point) (g : Guard) :
    Step (Bool × Nat × Detail) := do
  let readAt := fun p => readCell env owner (shift focus p) true
  let compare := fun (x y : Cell) => ((x == y) == g.polarity, 9, Detail.pair x y)
  pay env 2
  match g.test with
  | .blank p => return compare (← readAt p) none
  | .literal p glyph => return compare (← readAt p) (some glyph)
  | .equal p q =>
    pay env 1
    let x ← readAt p
    let y ← readAt q
    return ((x == y) == g.polarity, 10, .pair x y)
  | .frame p =>
    let loc := shift focus p
    let (x, y) := loc
    touch env loc
    let inside := 0 ≤ x && x < env.q.width && 0 ≤ y && y < env.q.height
    let value := match env.change with
      | some (.frame pos b) => if pos == loc then b else inside
      | _ => inside
    observe owner (.frame loc value)
    return (value == g.polarity, 9, .frame value)

private def applyTable (env : Env) (owner : Nat) (focus : Point) (table : Table)
    (ports : List Point) (dst : Nat) : Step Unit := do
  let values ← ports.enum.mapM fun (i, p) => readCell env owner (shift focus p) (i != dst)
  pay env (ports.length + table.length + 2)
  guard (values[dst]? == some none)
  let [row] := table.filter (fun row => row.eraseIdx dst == values.eraseIdx dst) | failure
  let some value := row[dst]? | failure
  let some dest := ports[dst]? | failure
  writeCell env (shift focus dest) value
  emit owner (.infer table ports dst) (ports.length + 16) (.value value) (some (table, row))

private structure Scope where
  entry : Point
  site : Site
  parent : Option Nat
  frames : List (Point × Point)

/-- One recursive descent follows one paid operation (including a walk
iteration). Thus the tick cap suffices as a depth bound even for zero walks. -/
private def execute (env : Env) (scope : Scope) (op : Op)
    (focus : Point) (incoming : Bool) : Nat → Step Unit
  | 0 => failure
  | fuel + 1 => do
    let key : Key := ⟨scope.site, focus, scope.frames, incoming, (← get).paper⟩
    if env.off == some key then return
    let owner := (← get).visits.length
    modify fun s => { s with visits := s.visits ++ [⟨key, scope.parent, []⟩] }
    let child := fun (body : List Op) (p : Point) (path : Site)
        (frames : List (Point × Point)) => do
      for (i, sub) in body.enum do
        execute env ⟨p, path ++ [i], some owner, frames⟩ sub p false fuel
    match op with
    | .copy src dst =>
      let v ← readCell env owner (shift focus src)
      let dest := shift focus dst
      guard ((← readCell env owner dest false).isNone)
      pay env 3
      writeCell env dest v
      emit owner (.copy src dst) 10 (.value v)
    | .put glyph dst =>
      let dest := shift focus dst
      guard ((← readCell env owner dest false).isNone)
      pay env 2
      writeCell env dest (some glyph)
      emit owner (.put glyph dst) 9 (.value (some glyph))
    | .infer table ports dst => applyTable env owner focus table ports dst
    | .branch g yes no =>
      let (b, w, d) ← testGuard env owner focus g
      emit owner (.branch g b) w d
      child (if b then yes else no) focus (scope.site ++ [b.toNat]) scope.frames
    | .atOffset dir body =>
      let p := shift focus dir
      pay env 1
      touch env p
      emit owner (.out dir) 1 (.location p)
      child body p scope.site scope.frames
      pay env 1
      emit owner (.back dir) 1 (.location focus)
    | .call v =>
      let some body := env.lib.lookup v | failure
      let some sid := env.ids.lookup v | failure
      pay env 1
      emit owner (.call sid) 1
      let s ← get
      let before : Start := ⟨s.paper, focus, s.footprint⟩
      child body focus scope.site scope.frames
      modify fun t => { t with calls := t.calls ++
        [⟨v, before, s.trace.length, t.trace.length, t.paper, t.footprint, scope.site.length⟩] }
    | .walk dir g steps final =>
      let p := if incoming then shift focus dir else focus
      if incoming then
        pay env 1
        touch env p
        emit owner (.advance dir) 1 (.location p)
      pay env 1
      emit owner (.iter dir g) 1 (.location p)
      let frames := scope.frames ++ [(scope.entry, p)]
      child steps p (scope.site ++ [0]) frames
      let (b, w, d) ← testGuard env owner p g
      emit owner (.stop dir g b) w d
      if b then
        child final p (scope.site ++ [1]) frames
      else
        execute env { scope with parent := some owner } op p (dir != (0,0)) fuel
      if incoming then
        pay env 1
        emit owner (.retreat dir) 1 (.location focus)

/-- Scratch outside the frame and the order in which ink was written are private. -/
def Question.visible (q : Question) (paper : Paper) : Paper :=
  let inside := paper.filter fun ((x,y), _) =>
    0 ≤ x && x < q.width && 0 ≤ y && y < q.height
  inside.mergeSort fun ((x,y), _) ((u,v), _) => x < u || (x == u && y ≤ v)

/-- Execute a public question or replay a callee from a recorded start.
A diagnostic rerun can bypass an exact visit key or substitute one input.
Failure covers undefined operations, exhausted resources and wrong answers.
No execution step consults a teaching order. -/
def run (limits : Limits) (lib : Library) (root : Nat) (q : Question)
    (off : Option Key := none) (change : Option Sample := none)
    (start : Option Start := none) : Option Run := do
  let some body := lib.lookup root | none
  let initial : Start := start.getD ⟨q.ink, (0,0), ⟨(0,0), (q.width - 1, q.height - 1)⟩⟩
  let (paper, maxInk) := match change with
    | some (.cell p v) =>
      let rest := initial.paper.filter (fun (item : Point × Nat) => item.1 != p)
      match v with
      | none => (rest, limits.maxInk)
      | some x => ((p,x) :: rest, limits.maxInk + (initial.paper.lookup p).isNone.toNat)
    | _ => (initial.paper, limits.maxInk)
  guard (1 ≤ limits.maxTicks && initial.footprint.area ≤ limits.maxFootprint &&
    paper.length ≤ maxInk)
  let env : Env := ⟨{ limits with maxInk }, lib, structuralIds lib, q, off, change⟩
  let mut s : State := { paper, footprint := initial.footprint }
  for (i, op) in body.enum do
    let scope : Scope := ⟨initial.origin, [i], none, []⟩
    let (_, t) ← (execute env scope op initial.origin false limits.maxTicks).run s
    s := t
  guard (start.isSome || q.accepts (q.visible s.paper))
  return s.toRun

end I9
