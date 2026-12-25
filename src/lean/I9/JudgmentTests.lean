import I9.Judgment

/-! Isolated teaching-order controls on synthetic exercise rows. -/
namespace I9.Controls

private def data : List (NameId × Lesson) := [
  (0, ⟨1, [[⟨8, []⟩]]⟩),
  (1, ⟨1, [[⟨8, [0]⟩]]⟩),
  (2, ⟨1, [[⟨8, [0]⟩, ⟨8, [1]⟩]]⟩)]
private def chain : List Edge := [(0,1), (1,2)]
private def checkOrder (edges : List Edge) (q : Prices := {}) :=
  judge q ⟨3,4,5⟩ [2] data [2,0,1] edges

#guard ((checkOrder chain).map Verdict.peaks) == some [(2,5/4),(0,2),(1,9/8)]
#guard (checkOrder chain { H := 2 }).isSome
#guard (checkOrder chain { H := 19/10 }).isNone
#guard (checkOrder chain { rho := 1 }).isNone
#guard (checkOrder [(0,1)]).isNone  -- optional lessons fail to prepare root
#guard (checkOrder ((0,2) :: chain)).isNone  -- redundant transitive edge
#guard (checkOrder ((2,0) :: chain)).isNone  -- cycle
#guard (checkOrder ((3,0) :: chain)).isNone  -- outside selected vertices
#guard (judge {} ⟨3,4,5⟩ [2] data [0,1] [(0,1)]).isNone  -- missing root
-- Sum of excess over c=1 is 1 + 1/3 + 2/3. Score is 12 + 3 + 2 + 3 + 2·3/2.
#guard ((checkOrder chain { rho := 1/3, c := 1, gamma := 3/2 }).map Verdict.objective) == some 23
#guard load (1/8) [0,1] [[⟨8,[0,1]⟩]] == 9/8
-- A real saving on an easier case fails the strict peak withdrawal test.
#guard (judge {} ⟨3,4,5⟩ [1] [(0, ⟨1,[[]]⟩), (1, ⟨2, [[⟨8,[0]⟩],[⟨16,[]⟩]]⟩)]
  [0,1] [(0,1)]).isNone
end I9.Controls
