import Practice
import Filling

/-! Small examples of what practice is enough for. -/

set_option autoImplicit false
namespace Ink.PracticeExamples

/-- See these marks, and write one at the place that lies here. -/
def rule (sees : List (Site × Option (Sign Nat))) (place : Site) (mark : Nat) : Step Nat := { sees := near sees, does := .write (nearTo sees place) (.mark mark) }

def sums : Subject Nat (Nat × Nat) where
  page | (a, b) => [((0, 0), a), ((0, 1), b)]
  right | (a, b), page => page.at (0, 2) = some (100 + a + b)
def fact (a b : Nat) : Entry Nat := .step <| rule [((0, 0), some (.mark a)), ((0, 1), some (.mark b))] (0, 2) (100 + a + b)
def four : List (Nat × Nat) := [(7, 8), (7, 3), (2, 8), (2, 3)]
def ask (questions : List (Nat × Nat)) : Practice Nat (Nat × Nat) := ⟨four.map fun pair => fact pair.1 pair.2, questions⟩
/-- 7 + 8 alone can be answered from one of the two numbers, whichever. Beside 7 + 3 it needs the 8, and beside 2 + 8 it needs the 7. -/
def misses (first second : Bool) : List (Look Nat) := (if first then [(fact 7 8, 0)] else []) ++ if second then [(fact 7 8, 1)] else []
theorem alone : Survives sums 2 [ask [(7, 8)]] (misses true false) ∧ Survives sums 2 [ask [(7, 8)]] (misses false true) ∧ ¬ Survives sums 2 [ask [(7, 8)]] (misses true true) := by decide +kernel
theorem beside : ¬ Survives sums 2 [ask [(7, 8), (7, 3)]] (misses false true) ∧ Survives sums 2 [ask [(7, 8), (7, 3)]] (misses true false) ∧
    ¬ Survives sums 2 [ask [(7, 8), (2, 8)]] (misses true false) := by decide +kernel
/-- All four together are enough. -/
theorem mixed : Ready sums 2 (ask []).all [ask four] four :=
  ready_of_one (by decide +kernel) List.mem_cons_self (by decide +kernel) (by decide +kernel)
/-- Neither do they have to come all together. For three of the sums, the two pairs that share a number are enough. -/
def three : List (Nat × Nat) := [(7, 8), (7, 3), (2, 8)]
def pair (questions : List (Nat × Nat)) : Practice Nat (Nat × Nat) := ⟨three.map fun pair => fact pair.1 pair.2, questions⟩
theorem in_pairs : Ready sums 2 (pair []).all [pair [(7, 8), (7, 3)], pair [(7, 8), (2, 8)]] three :=
  ready_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- One at a time, each sum can be answered from its first number. That isn't enough for all four, because two of them begin with 7. -/
theorem one_at_a_time : ¬ Ready sums 2 (ask []).all (four.map fun pair => ask [pair]) four := fun ready => by
  have := ready.2 (four.map fun pair => (fact pair.1 pair.2, 1)) (by decide +kernel)
  revert this; decide +kernel

/-- Telling isn't enough: “not just the 7, and not just the 8”, with 7 + 8 alone, leaves either number enough. -/
def short (below : Int) (mark : Nat) : Step Nat := rule [((0, 0), some (.mark mark))] (0, below) 115
def warned : Practice Nat (Nat × Nat) :=
  ⟨[.step (short 2 7), .step (short 1 8), .limit ⟨short 2 7, []⟩, .limit ⟨short 1 8, []⟩, fact 7 8], [(7, 8)]⟩
theorem telling : Survives sums 2 [warned] (misses true false) ∧ Survives sums 2 [warned] (misses false true) := by decide +kernel

/-- A cue can be there only to save work. A helper note is worth writing for 3 and not for 4, and only practice with both shows that. -/
def divisor : Subject Nat Nat where
  page n := [((0, 0), n), ((0, 1), 9)]
  right n page := page.at (0, 2) = some (100 + n)
def note : Entry Nat := .step <| rule [((0, 1), some (.mark 9)), ((0, 0), some (.mark 3))] (0, 3) 50
def helped : List (Entry Nat) := [note, .step <| rule [((0, 0), some (.mark 50))] (0, -1) 103, .step <| rule [((0, 0), some (.mark 4))] (0, 2) 104]
theorem saves : (Practice.mk helped [3]).GoesWell divisor 3 [(note, 1)] ∧ ¬ (Practice.mk helped [3, 4]).GoesWell divisor 3 [(note, 1)] := by decide +kernel

/-- Using “0 × anything is 0” for both of these is no mistake. -/
def products : Subject Nat (Nat × Nat) where
  page | (a, b) => [((0, 0), a), ((0, 1), b)]
  right | (a, b), page => page.at (0, 2) = some (100 + a * b)
def product (a b : Nat) : Entry Nat := .step <| rule [((0, 0), some (.mark a)), ((0, 1), some (.mark b))] (0, 2) (100 + a * b)
theorem zeros : Survives products 2 [⟨[product 0 3, product 0 4], [(0, 3), (0, 4)]⟩] [(product 0 3, 1), (product 0 4, 1)] := by decide +kernel

/-- Two gaps that hide each other. 7 + 8 is held back beside 20 and 21 together, where something else is wanted. Someone who looks only at the 7, and
holds back beside 20 alone, passes this practice. The practice isn't enough, because they get 7 + 3 wrong when there is no 20. -/
def hidden : Subject Nat (List Nat) where
  page marks := marks.zipIdx.map fun (mark, place) => ((0, (place : Int)), mark)
  right marks page := page.at (0, 9) = some (match marks with | [7, 8] => 115 | [7, 8, 20] => 115 | [7, 8, 20, 21] => 200 | _ => 110)
def sum : Step Nat := rule [((0, 0), some (.mark 7)), ((0, 1), some (.mark 8))] (0, 9) 115
def other (place : Int) (mark answer : Nat) : Entry Nat := .step <| rule [((0, 0), some (.mark mark))] (0, 9 - place) answer
def notBoth : Limit Nat := ⟨sum, near [((0, 2), some (.mark 20)), ((0, 3), some (.mark 21))]⟩
def sevenThree : Entry Nat := other 1 3 110
def masked : Practice Nat (List Nat) :=
  ⟨[.step sum, .limit notBoth, sevenThree, other 3 21 200], [[7, 8], [7, 3, 20], [7, 8, 20, 21]]⟩
theorem not_ready : ¬ Ready hidden 3 masked.all [masked] [[7, 3]] := fun ready => by
  have := ready.2 [(.step sum, 1), (.limit notBoth, 2)] (by decide +kernel)
  revert this; decide +kernel

/-- Later practice can put one of the two gaps right and leave the other. Whoever then still looks only at the 7 has nothing to hide it any more. -/
def onlyTheLimit : Practice Nat (List Nat) := ⟨masked.all, [[7, 8, 20], [7, 8, 20, 21]]⟩
theorem still_not_ready : ¬ Ready hidden 3 masked.all [masked, onlyTheLimit] [[7, 3]] := fun ready => by
  have := ready.2 [(.step sum, 1)] (by decide +kernel)
  revert this; decide +kernel

/-- Pages of 7 + 8 and 7 + 3 correct the other gap. The sum is to blame for that, and the limit isn't. -/
theorem blame : Corrects hidden 3 [masked] ⟨[.step sum, .limit notBoth, sevenThree], [[7, 8], [7, 3]]⟩ (.step sum) ∧
    ¬ Corrects hidden 3 [masked] ⟨[.step sum, .limit notBoth, sevenThree], [[7, 8], [7, 3]]⟩ (.limit notBoth) := by decide +kernel

/-- A practice that can't be done with the rules as stated covers nothing. -/
theorem impossible : ¬ Ready sums 2 [fact 7 8] [⟨[fact 7 8], [(7, 8), (2, 3)]⟩] four := fun ready => absurd ready.1 (by decide +kernel)

/-- Two signs of the same thing that are never seen apart. A verb is plural after “les” (20) and after a noun in -s (21), and each of them holds back the
singular. On pages with both signs or neither, a learner who has only picked up one of them gets everything right. So the practice isn't enough for a
page with one sign. -/
def verbs : Subject Nat (Bool × Bool) where
  page | (first, second) => [((0, 0), 7)] ++ (if first then [((0, 1), 20)] else []) ++ if second then [((0, 2), 21)] else []
  right | (first, second), page => page.at (0, 3) = some (if first || second then 2 else 1)
def singular : Step Nat := rule [((0, 0), some (.mark 7))] (0, 3) 1
def plural (place : Int) (mark : Nat) : Entry Nat := .step <| rule [((0, 0), some (.mark mark))] (0, 3 - place) 2
def notBeside (place : Int) (mark : Nat) : Entry Nat := .limit ⟨singular, near [((0, place), some (.mark mark))]⟩
def signs : List (Entry Nat) := [.step singular, plural 1 20, notBeside 1 20, plural 2 21, notBeside 2 21]
theorem never_apart : ¬ Ready verbs 2 signs [⟨signs, [(true, true), (false, false)]⟩] [(false, true)] := fun ready => by
  have := ready.2 [(plural 2 21, 0), (notBeside 2 21, 0)] (by decide +kernel)
  revert this; decide +kernel

/-- A note that saves work for 3, and is wasted for 4. After pages of 3 and pages of 4, never mixed, a learner may still write it for both. They get every
answer right, but the tasks take them more work than the DAG claims, so the DAG isn't ready. -/
theorem wasted : ¬ Ready divisor 3 helped [⟨helped, [3]⟩, ⟨helped, [4]⟩] [3, 4] := fun ready => by
  have := ready.2 [(note, 1)] (by decide +kernel)
  revert this; decide +kernel

end Ink.PracticeExamples
