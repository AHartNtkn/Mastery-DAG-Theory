import I9.Machine
import I9.Rows

/-!
I9 §4. Evidence comes only from the supplied external questions. Bypasses,
substitutions and invocation replays test those executions and add no practice.
The resulting rows retain individual charges rather than grouping charges
with identical suppliers. Their sum and the maximum over exercises are unchanged.
-/
namespace I9

structure Evidence where
  ticks : Nat
  area : Nat
  lessons : List (NameId × Lesson)
  deriving Repr, DecidableEq

namespace Transfer

/-- Each invocation inherits the observations of its entire external execution. -/
structure Origin where
  occurrence : Nat
  observed : List Sample
  fails : Sample → Bool

structure Position where
  token : Token
  weight : Nat
  fact : Option Fact
  markedSite : Option Site

structure Exercise where
  vertex : NameId
  origin : Origin
  positions : List Position

/-- Disabling the same transition at the same state must break the solution.
Every enclosing visit must independently pass this test as well. -/
def marks (visits : List Visit) (fails : Key → Bool) : Array Bool :=
  visits.foldl (fun prior visit =>
    let enclosing := match visit.parent with
      | none => true
      | some i => prior.getD i false
    prior.push (enclosing && fails visit.key)) #[]

def varies : Sample → Sample → Bool
  | .cell p a, .cell q b => p == q && a != b
  | .frame p a, .frame q b => p == q && a != b
  | _, _ => false

def contrast (a b : Origin) : Bool :=
  a.occurrence != b.occurrence && a.observed.any fun x =>
    b.observed.any fun y => varies x y && (a.fails y || b.fails x)

/-- For each site, seek two exercises from contrasting external occurrences.
Calls within one external run cannot establish recurrence by themselves. -/
def recurring (xs : List Exercise) (site : Site) : Bool :=
  let uses := xs.filter (fun x => x.positions.any (fun p => p.markedSite == some site))
  uses.any (fun x => uses.any (fun y => contrast x.origin y.origin))

structure Exports where
  vertex : NameId
  breadth : Nat
  words : List (List Token)
  facts : List Fact

def exports (v : NameId) (xs : List Exercise) : Exports :=
  let positions := xs.flatMap Exercise.positions
  let sites := (positions.filterMap Position.markedSite).eraseDups.filter (recurring xs)
  let eligible := fun (p : Position) => p.markedSite.any sites.contains
  let words := xs.map (fun x => x.positions.map Position.token)
  let breadth := words.eraseDups.length + (positions.filterMap Position.fact).eraseDups.length
  let patterns := xs.filterMap fun x =>
    if !x.positions.isEmpty && x.positions.all eligible then some (x.positions.map Position.token)
    else none
  ⟨v, breadth, patterns.eraseDups, ((positions.filter eligible).filterMap Position.fact).eraseDups⟩

/-- Include every matching interval containing i, including overlaps.
A single unmarked position disqualifies the entire match. -/
def coversAt (ps : List Position) (i : Nat) (pattern : List Token) : Bool :=
  (List.range (i+1)).any fun start =>
    let part := (ps.drop start).take pattern.length
    i < start + pattern.length && part.all (fun p => p.markedSite.isSome) &&
      part.map Position.token == pattern

/-- Inference carries a separate one-unit support charge. The query may be
familiar even if its exact canonical fact has never been demonstrated. -/
def charges (sources : List Exports) (x : Exercise) : Row :=
  let others := sources.filter (fun s => s.vertex != x.vertex)
  x.positions.enum.flatMap fun (i, p) =>
    let procedural := others.filter (fun s => s.words.any (coversAt x.positions i))
    let support := p.fact.toList.map fun fact =>
      let known := others.filter (fun s => p.markedSite.isSome && s.facts.contains fact)
      Charge.mk 8 (known.map Exports.vertex)
    Charge.mk p.weight (procedural.map Exports.vertex) :: support

def lessons (xs : List Exercise) : List (NameId × Lesson) :=
  let group := fun v => xs.filter (fun x => x.vertex == v)
  let sources := (xs.map Exercise.vertex).eraseDups.map (fun v => exports v (group v))
  sources.map fun s =>
    (s.vertex, ⟨s.breadth, (group s.vertex).map (charges sources)⟩)

/-- The callee replay starts a fresh visit numbering, so ignore the owner. -/
def eventsAgree (a b : List Event) : Bool :=
  let values := fun (e : Event) => (e.token, e.weight, e.fact, e.detail)
  a.map values == b.map values

/-- A compulsory skill owns only its external runs. All other called skills
are candidates for separate teaching. Restore their local site coordinates
by dropping the invocation path, retaining nested paths inside the callee. -/
def exercises (limits : Limits) (lib : Library) (roots : List NameId)
    (occurrence root : Nat) (q : Question) (r : Run) : Option (List Exercise) := do
  let marked := marks r.visits (fun k => (run limits lib root q (off := some k)).isNone)
  let samples := r.visits.enum.flatMap fun (i, v) =>
    if marked.getD i false then v.samples else []
  let origin : Origin := ⟨occurrence, samples.eraseDups,
    fun s => (run limits lib root q (change := some s)).isNone⟩
  let localize := fun (depth : Nat) (e : Event) =>
    let site := if marked.getD e.owner false then
      r.visits[e.owner]?.map (fun v => v.key.site.drop depth)
      else none
    Position.mk e.token e.weight e.fact site
  let auxiliary ← (r.calls.filter (fun c => !roots.contains c.callee)).mapM fun c => do
    let replay ← run limits lib c.callee q (start := some c.before)
    let body := (r.trace.drop c.left).take (c.right - c.left)
    guard (replay.paper == c.paper && replay.footprint == c.footprint &&
      eventsAgree replay.trace body)
    pure (Exercise.mk c.callee origin (body.map (localize c.depth)))
  return ⟨root, origin, r.trace.map (localize 0)⟩ :: auxiliary

end Transfer

/-- Precondition: a statically valid I9 library, its complete list of stored
facts, and one entry per external occurrence. Replays and diagnostics count
neither toward external resource totals nor toward use of stored facts. -/
def evidence (limits : Limits) (lib : Library) (requests : List (NameId × Question))
    (storedFacts : List Fact) : Option Evidence := do
  let roots := (requests.map Prod.fst).eraseDups
  let results ← requests.enum.mapM fun (i, root, q) => do
    let r ← run limits lib root q
    let xs ← Transfer.exercises limits lib roots i root q r
    pure (r, xs)
  let runs := results.map Prod.fst
  let used := runs.flatMap (fun r => r.trace.filterMap Event.fact)
  guard (storedFacts.all used.contains)
  return ⟨(runs.map Run.ticks).sum, runs.foldl (fun m r => max m r.footprint.area) 0,
    Transfer.lessons (results.flatMap Prod.snd)⟩

end I9
