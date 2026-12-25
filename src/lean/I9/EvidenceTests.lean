import I9.Evidence

namespace I9.Transfer

-- Changing the input is insufficient when both substituted replays succeed.
private def sampleRun (i : Nat) (fails : Bool) : Origin :=
  ⟨i, [.cell (0, 0) (some i)], fun _ => fails⟩

example : contrast (sampleRun 0 false) (sampleRun 1 false) = false := rfl
example : contrast (sampleRun 0 true) (sampleRun 1 false) = true := rfl

-- Test the matcher in isolation. Two overlapping words cover three positions.
-- With the middle owner unmarked, neither copy of the word transfers.
private def step : Position := ⟨.call 1, 1, none, some [0]⟩
private def pair : Exports := ⟨0, 1, [[step.token, step.token]], []⟩

example : charges [pair] ⟨1, sampleRun 2 false, [step, step, step]⟩ =
    [⟨1, [0]⟩, ⟨1, [0]⟩, ⟨1, [0]⟩] := rfl
example : charges [pair] ⟨1, sampleRun 2 false, [step, {step with markedSite := none}, step]⟩ =
    [⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩] := rfl

-- Only the procedure transfers to a new fact in the same relation.
private def query (i : Nat) : Position :=
  let table := [[some 0, some 0], [some 1, some 1]]
  ⟨.infer table [(0, 0), (1, 0)] 1, 18, some (table, [some i, some i]), some [0]⟩

example : charges [⟨0, 2, [[(query 0).token]], (query 0).fact.toList⟩]
    ⟨1, sampleRun 1 false, [query 1]⟩ = [⟨18, [0]⟩, ⟨8, []⟩] := rfl

end I9.Transfer
