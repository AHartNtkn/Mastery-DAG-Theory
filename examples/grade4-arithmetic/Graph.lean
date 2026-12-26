import Lean
import Methods

namespace Grade4.CallGraph
open Lean Meta Elab Command

abbrev NameSet := Std.TreeSet Name Name.quickCmp

private def userName (name : Name) : Name := (privateToUserName? name).getD name

/-- References in computational terms, with types and proofs skipped. -/
private partial def computationalReferences (expression : Lean.Expr) (found : NameSet) :
    MetaM NameSet := do
  if ← isProof expression then return found
  if ← isType expression then return found
  match expression with
  | .const name _ => pure (found.insert name)
  | .app .. =>
      let found ← computationalReferences expression.getAppFn found
      expression.getAppArgs.foldlM (fun references argument =>
        computationalReferences argument references) found
  | .lam name type body binderInfo =>
      withLocalDecl name binderInfo type fun binder =>
        computationalReferences (body.instantiate1 binder) found
  | .letE name type value body _ =>
      let found ← computationalReferences value found
      withLetDecl name type value fun binder =>
        computationalReferences (body.instantiate1 binder) found
  | .proj _ _ body | .mdata _ body => computationalReferences body found
  | _ => pure found

/-- The exported computational declarations in the arithmetic implementation. -/
private def declaredMethods (environment : Environment) : NameSet :=
  environment.constants.fold (fun methods name information =>
    match information with
    | .defnInfo _ =>
        if (userName name).getPrefix == `Grade4.Methods then methods.insert name else methods
    | _ => methods) {}

/-- Equation right sides expose recursive calls compiled into recursors or fixpoints. -/
private def equationReferences (name : Name) : MetaM NameSet := do
  let some equations ← getEqnsFor? name | return {}
  equations.foldlM (fun found equation => do
    forallTelescope (← getConstInfo equation).type fun _ body => do
      let some (_, _, rhs) ← matchEq? body | throwError "Expected an equation for {name}"
      computationalReferences rhs found) {}

/-- References to named methods, through any compiler auxiliaries of the caller. -/
private partial def methodDependencies (methods : NameSet) (owner : Name) :
    MetaM (NameSet × Bool) := do
  let environment ← getEnv
  let rec visit (pending : List Name) (visited dependencies : NameSet) (recursive : Bool) :
      MetaM (NameSet × Bool) := do
    match pending with
    | [] => return (dependencies, recursive)
    | next :: remaining =>
        if visited.contains next then
          visit remaining visited dependencies recursive
        else
          let visited := visited.insert next
          match environment.find? next with
          | some (.defnInfo information) =>
              let references ← computationalReferences information.value {}
              let references ← if next == owner then
                pure (references.union (← equationReferences owner))
              else
                pure references
              let recursive := recursive || references.contains owner
              let dependencies := references.foldl (fun result name =>
                if name != owner && methods.contains name then result.insert name else result)
                dependencies
              let auxiliaries := references.toList.filter fun name =>
                name != owner && (userName owner).isPrefixOf (userName name)
              visit (auxiliaries ++ remaining) visited dependencies recursive
          | _ => visit remaining visited dependencies recursive
  visit [owner] {} {} false

structure Method where
  name : Name
  label : String
  calls : List Name
  recursive : Bool

private def displayName (name : Name) : String := (userName name).getString!

/-- The frozen task IDs, their predicates, and the methods that solve them. -/
private def taskRoots : List (String × Name × Name) :=
  [ ("add", `Grade4.addCorrect, `Grade4.Methods.add),
    ("subtract", `Grade4.subtractCorrect, `Grade4.Methods.subtract),
    ("multiply", `Grade4.multiplyCorrect, `Grade4.Methods.multiply),
    ("divmod", `Grade4.divmodCorrect, `Grade4.Methods.divmod),
    ("compare", `Grade4.compareCorrect, `Grade4.Methods.compareWhole),
    ("round_to_place", `Grade4.roundToPlaceCorrect, `Grade4.Methods.roundToPlace),
    ("eval_expr", `Grade4.evalExprCorrect, `Grade4.Methods.evalExpr),
    ("is_prime", `Grade4.isPrimeCorrect, `Grade4.Methods.isPrime),
    ("gcd", `Grade4.gcdCorrect, `Grade4.Methods.gcd),
    ("lcm", `Grade4.lcmCorrect, `Grade4.Methods.lcm),
    ("reduce_fraction", `Grade4.reduceFractionCorrect, `Grade4.Methods.reduceFraction),
    ("compare_fraction", `Grade4.compareFractionCorrect, `Grade4.Methods.compareFraction),
    ("add_fraction", `Grade4.addFractionCorrect, `Grade4.Methods.addFraction),
    ("subtract_fraction", `Grade4.subtractFractionCorrect, `Grade4.Methods.subtractFraction),
    ("multiply_fraction_whole", `Grade4.multiplyFractionWholeCorrect, `Grade4.Methods.multiplyFractionWhole),
    ("improper_to_mixed", `Grade4.improperToMixedCorrect, `Grade4.Methods.improperToMixed),
    ("mixed_to_improper", `Grade4.mixedToImproperCorrect, `Grade4.Methods.mixedToImproper),
    ("fraction_to_decimal", `Grade4.fractionToDecimalCorrect, `Grade4.Methods.fractionToDecimal),
    ("decimal_to_fraction", `Grade4.decimalToFractionCorrect, `Grade4.Methods.decimalToFraction),
    ("compare_decimal", `Grade4.compareDecimalCorrect, `Grade4.Methods.compareDecimal),
    ("factors", `Grade4.factorsCorrect, `Grade4.Methods.factors),
    ("place_value", `Grade4.placeValueCorrect, `Grade4.Methods.placeValue) ]

/-- Check that the method's proof closes the indicated task on the same input. -/
private def assertTaskProof (task : String) (contract method : Name) : MetaM Unit := do
  let theoremName := method.getPrefix.str (method.getString! ++ "_spec")
  let information ← getConstInfo theoremName
  unless information.isTheorem do
    throwError "Expected a correctness theorem {theoremName} for {task}"
  forallTelescope information.type fun inputs conclusion => do
    let [input] := inputs.toList |
      throwError "Expected one task input in the proof for {task}"
    let [contractInput, result] := conclusion.getAppArgs.toList |
      throwError "Expected an input and result in the conclusion for {task}"
    let [methodInput] := result.getAppArgs.toList |
      throwError "Expected a method applied to the input for {task}"
    unless conclusion.getAppFn.isConstOf contract && result.getAppFn.isConstOf method &&
        input == contractInput && input == methodInput do
      throwError "The proof for {task} must conclude {contract} input ({method} input)"

private def assertTaskCoverage (environment : Environment) (methods : NameSet) : MetaM Unit := do
  let contracts : NameSet := environment.constants.fold (fun found name information =>
    match information with
    | .defnInfo _ =>
        if name.getPrefix == `Grade4 && name.getString!.endsWith "Correct" then
          found.insert name
        else found
    | _ => found) {}
  let mapped := taskRoots.foldl (fun (found : NameSet) (_, contract, _) =>
    found.insert contract) {}
  unless contracts.toList == mapped.toList && mapped.size == taskRoots.length do
    throwError "The call graph must map every Grade 4 correctness predicate exactly once"
  for (task, contract, method) in taskRoots do
    unless methods.contains method do
      throwError "Missing Grade 4 method {method} for task {task}"
    assertTaskProof task contract method

private def assertAcyclic (methods : List Method) : MetaM Unit := do
  let mut settled : NameSet := {}
  for _ in methods do
    for method in methods do
      if method.calls.all (settled.contains ·) then
        settled := settled.insert method.name
  let unresolved := methods.filter fun method => !settled.contains method.name
  unless unresolved.isEmpty do
    throwError "Cycle in the method graph: {unresolved.map (displayName ·.name)}"

private def renderMethod (method : Method) (task : String := "—") : String :=
  let calls := if method.calls.isEmpty then "—" else
    String.intercalate ", " (method.calls.map fun name => s!"`{displayName name}`")
  let recursion := if method.recursive then "Yes" else "—"
  s!"| {task} | `{displayName method.name}` | {method.label} | {calls} | {recursion} |"

private def render (methods : List Method) : String :=
  "# Grade 4 arithmetic method call DAG\n\n" ++
  "An edge from a method to another method means that the first method calls " ++
  "the second. These edges record method composition. The Ink preparation experiment measures " ++
  "changes in residual work under mastery and reports that measurement separately.\n\n" ++
  "| Task | Method | Operation | Direct calls | Recursive |\n" ++
  "|---|---|---|---|---|\n" ++
  String.intercalate "\n" (taskRoots.filterMap fun (task, _, name) =>
    (methods.find? (·.name == name)).map fun method => renderMethod method s!"`{task}`") ++ "\n" ++
  String.intercalate "\n" ((methods.filter fun method =>
    !(taskRoots.any fun (_, _, name) => name == method.name)).map (renderMethod ·)) ++ "\n"

elab "#write_grade4_call_graph" : command => liftTermElabM do
  let environment ← getEnv
  let names := declaredMethods environment
  assertTaskCoverage environment names
  let methods ← (names.toArray.qsort fun a b => displayName a < displayName b).toList.mapM fun name => do
    let documentation ← findDocString? environment name
    let label := String.intercalate " " ((documentation.getD (displayName name)).trimAscii.toString.splitOn "\n")
    let (calls, recursive) ← methodDependencies names name
    return ({ name, label, calls := calls.toList, recursive } : Method)
  assertAcyclic methods
  IO.FS.writeFile "DAG.md" (render methods)

#write_grade4_call_graph

end Grade4.CallGraph
