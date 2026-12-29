import Lean

/-! Checks that nothing in these modules rests on an axiom beyond the three that Lean's own library uses. In particular, no proof is left
open, and none relies on compiled code. -/

open Lean

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def check (modules : List Name) : CoreM Bool := do
  let env ← getEnv
  let mut count := 0
  let mut fine := true
  for name in modules do
    let some index := env.getModuleIdx? name | throwError "no module {name}"
    for constant in env.header.moduleData[index]!.constNames do
      if constant.isInternalDetail then continue
      count := count + 1
      for used in ← collectAxioms constant do
        unless allowed.contains used do
          IO.eprintln s!"{name}: {constant} depends on {used}"
          fine := false
  IO.println s!"Checked the axioms of {count} definitions and proofs in {modules.length} files."
  return fine

unsafe def main (arguments : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let modules := arguments.map (·.toName)
  let env ← importModules (modules.toArray.map ({ module := · })) {} (loadExts := true)
  let (fine, _) ← (check modules).toIO { fileName := "", fileMap := default } { env }
  return if fine then 0 else 1
