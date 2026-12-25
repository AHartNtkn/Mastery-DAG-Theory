import I9.Machine

/-! I9 library checks before execution. These inspect both arms of every
branch and all definitions, including those never reached on the questions.
The ordered glyph vocabulary and allowed relative offsets are public inputs. -/
namespace I9

structure SyntaxLimits where
  glyphs : List Nat := List.range 20
  window : List Point :=
    let axis : List Int := [-2,-1,0,1,2]
    axis.flatMap fun x => axis.map (x, ·)
  maxLength : Nat := 1000
  maxArity : Nat := 4
  maxRows : Nat := 256
  deriving Repr

namespace Static

private def permutations : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (permutations xs).flatMap fun ys =>
      (List.range (ys.length + 1)).map fun i => ys.take i ++ [x] ++ ys.drop i

/-- Row order is lexicographic, with blank before any glyph. The least
sorted variant under all permutations of the columns is canonical. -/
def canonical (cfg : SyntaxLimits) (table : Table) (arity : Nat) : Bool :=
  let alphabet := none :: cfg.glyphs.map some
  let rows : List (List Nat) := table.map (fun row => row.map (fun x => alphabet.indexOf x))
  !rows.isEmpty && rows.length ≤ cfg.maxRows &&
    rows.all (fun r => r.length == arity && r.all (· < alphabet.length)) &&
    rows.eraseDups == rows && rows.mergeSort == rows &&
    (permutations (List.range arity)).all fun cols =>
      let variant : List (List Nat) := rows.map fun r => cols.map (fun i => r.getD i 0)
      decide (rows ≤ variant.mergeSort)

mutual
private def flatten : Op → List Op
  | .atOffset d xs => .atOffset d xs :: flattenBody xs
  | .branch g xs ys => .branch g xs ys :: (flattenBody xs ++ flattenBody ys)
  | .walk d g xs ys => .walk d g xs ys :: (flattenBody xs ++ flattenBody ys)
  | op => [op]

private def flattenBody : List Op → List Op
  | [] => []
  | op :: rest => flatten op ++ flattenBody rest
end

private def guardLength (cfg : SyntaxLimits) (g : Guard) : Option Nat := do
  match g.test with
  | .blank p | .frame p => guard (cfg.window.contains p) ; return 1
  | .literal p n => guard (cfg.window.contains p && cfg.glyphs.contains n) ; return 2
  | .equal p q => guard (p != q && cfg.window.contains p && cfg.window.contains q) ; return 2

private def direction (cfg : SyntaxLimits) (p : Point) : Bool :=
  cfg.window.contains p && p.1.natAbs ≤ 1 && p.2.natAbs ≤ 1

private def opLength (cfg : SyntaxLimits) (op : Op) : Option Nat := do
  match op with
  | .copy p q =>
    guard (p != q && cfg.window.contains p && cfg.window.contains q)
    return 3
  | .put n p =>
    guard (cfg.glyphs.contains n && cfg.window.contains p)
    return 3
  | .infer table ports dst =>
    guard (dst < ports.length && ports.length ≤ cfg.maxArity)
    guard (ports.all cfg.window.contains && ports.eraseDups == ports)
    guard (canonical cfg table ports.length)
    return 1 + ports.length
  | .atOffset d _ =>
    guard (direction cfg d && d != (0,0))
    return 2
  | .branch g _ _ => return 1 + (← guardLength cfg g)
  | .walk d g _ _ =>
    guard (direction cfg d)
    return 2 + (← guardLength cfg g)
  | .call _ => return 1

/-- A definition becomes available only once every callee is available.
An unresolved reference or a cycle leaves at least one definition missing. -/
private def resolved (defs : Library) : Bool := Id.run do
  let mut ready : List Nat := []
  for _ in [:defs.length] do
    for (name, ops) in defs do
      if !ready.contains name && ops.all (fun
        | .call v => ready.contains v
        | _ => true) then ready := name :: ready
  return ready.length == defs.length

private def validQuestion (cfg : SyntaxLimits) (q : Question) : Bool :=
  q.width > 0 && q.height > 0 && (q.ink.map Prod.fst).eraseDups.length == q.ink.length &&
    q.ink.all fun ((x,y),n) =>
      0 ≤ x && x < q.width && 0 ≤ y && y < q.height && cfg.glyphs.contains n

end Static

open Static in
/-- Check a finite library and recover its description length and all facts.
A question's acceptance function is supplied separately from the library. -/
def validate (cfg : SyntaxLimits) (lib : Library) (requests : List (Nat × Question)) :
    Option (Nat × List Fact) := do
  guard (!cfg.glyphs.isEmpty && cfg.glyphs.eraseDups == cfg.glyphs && cfg.window.contains (0,0))
  let roots := (requests.map Prod.fst).eraseDups
  let names := lib.map Prod.fst
  guard (!roots.isEmpty && roots.all names.contains && names.eraseDups == names)
  guard (requests.all (fun (_, q) => validQuestion cfg q))
  let defs := lib.map (fun (name, ops) => (name, flattenBody ops))
  guard (resolved defs)
  let ops := defs.flatMap Prod.snd
  let lengths ← ops.mapM (opLength cfg)
  let tables := (ops.filterMap (fun
    | .infer table _ _ => some table
    | _ => none)).eraseDups
  let facts := tables.flatMap (fun t => t.map (t, ·))
  let length := lib.length - roots.length + lengths.sum + (facts.map (fun f => f.2.length)).sum
  guard (length ≤ cfg.maxLength)
  return (length, facts)

end I9
