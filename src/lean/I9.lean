import I9.Interface
import I9.Static
import I9.Evidence
import I9.Judgment

/-! Draft I9 Rev 4 judgment of a supplied curriculum. Each pair in requests
denotes one external exercise, including duplicates. The library's call
graph and the selected teaching order are distinct. -/
namespace I9

structure Problem where
  requests : List (NameId × Question)
  syntaxLimits : SyntaxLimits := {}
  limits : Limits := {}
  prices : Prices := {}

structure Curriculum where
  library : Library
  vertices : List NameId
  covers : List Edge

/-- Recompute all work from the proposed methods before pricing the order. -/
def verify (problem : Problem) (candidate : Curriculum) : Option (Base × Verdict) := do
  let requests := problem.requests
  let lib := candidate.library
  let (length, facts) ← validate problem.syntaxLimits lib requests
  let ev ← evidence problem.limits lib requests facts
  let base := Base.mk length ev.ticks ev.area
  let roots := (requests.map Prod.fst).eraseDups
  let result ← judge problem.prices base roots ev.lessons candidate.vertices candidate.covers
  return (base, result)

end I9
