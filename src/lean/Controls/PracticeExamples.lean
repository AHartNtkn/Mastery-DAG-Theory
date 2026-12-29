import Practice

/-! Small examples of what practice is enough for. -/

set_option autoImplicit false
namespace Ink.PracticeExamples

def sums : Subject Nat (Nat × Nat) where
  page | (a, b) => [((0, 0), a), ((0, 1), b)]
  right | (a, b), page => page.at (0, 2) = some (100 + a + b)
def fact (a b : Nat) : Entry Nat := .step ⟨[((0, 0), some (.mark a)), ((0, 1), some (.mark b))], [], .write (0, 2) (.mark (100 + a + b))⟩
def four : List (Nat × Nat) := [(7, 8), (7, 3), (2, 8), (2, 3)]
def ask (questions : List (Nat × Nat)) : Practice Nat (Nat × Nat) := ⟨four.map fun pair => fact pair.1 pair.2, questions⟩
/-- 7 + 8 alone can be answered from one of the two numbers, whichever. Beside 7 + 3 it needs the 8, and beside 2 + 8 it needs the 7. -/
def misses (first second : Bool) : List (Look Nat) := (if first then [(fact 7 8, 0)] else []) ++ if second then [(fact 7 8, 1)] else []
theorem alone : Survives sums 2 [ask [(7, 8)]] (misses true false) ∧ Survives sums 2 [ask [(7, 8)]] (misses false true) ∧ ¬ Survives sums 2 [ask [(7, 8)]] (misses true true) := by decide +kernel
theorem beside : ¬ Survives sums 2 [ask [(7, 8), (7, 3)]] (misses false true) ∧ Survives sums 2 [ask [(7, 8), (7, 3)]] (misses true false) ∧
    ¬ Survives sums 2 [ask [(7, 8), (2, 8)]] (misses true false) := by decide +kernel
/-- All four together are enough. -/
theorem mixed : Ready sums 2 (ask []).all [ask four] four := ready_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- Neither do they have to come all together. The four pairs that share a number are enough. -/
theorem in_pairs : Ready sums 2 (ask []).all [ask [(7, 8), (7, 3)], ask [(7, 8), (2, 8)], ask [(2, 3), (7, 3)], ask [(2, 3), (2, 8)]] four :=
  ready_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- One at a time, each sum can be answered from its first number. That isn't enough for all four, because two of them begin with 7. -/
theorem one_at_a_time : ¬ Ready sums 2 (ask []).all (four.map fun pair => ask [pair]) four := fun ready => by
  have := ready.2 (four.map fun pair => (fact pair.1 pair.2, 1)) (by decide +kernel)
  revert this; decide +kernel

/-- Telling isn't enough: “not just the 7, and not just the 8”, with 7 + 8 alone, leaves either number enough. -/
def short (site : Site) (mark : Nat) : Step Nat := ⟨[(site, some (.mark mark))], [], .write (0, 2) (.mark 115)⟩
def warned : Practice Nat (Nat × Nat) :=
  ⟨[.step (short (0, 0) 7), .step (short (0, 1) 8), .limit ⟨short (0, 0) 7, []⟩, .limit ⟨short (0, 1) 8, []⟩, fact 7 8], [(7, 8)]⟩
theorem telling : Survives sums 2 [warned] (misses true false) ∧ Survives sums 2 [warned] (misses false true) := by decide +kernel

/-- A cue can be there only to save work. A helper note is worth writing for 3 and not for 4, and only practice with both shows that. -/
def divisor : Subject Nat Nat where
  page n := [((0, 0), n), ((0, 1), 9)]
  right n page := page.at (0, 2) = some (100 + n)
def note : Entry Nat := .step ⟨[((0, 1), some (.mark 9)), ((0, 0), some (.mark 3))], [], .write (0, 3) (.mark 50)⟩
def helped : List (Entry Nat) := [note, .step ⟨[((0, 3), some (.mark 50))], [], .write (0, 2) (.mark 103)⟩, .step ⟨[((0, 0), some (.mark 4))], [], .write (0, 2) (.mark 104)⟩]
theorem saves : (Practice.mk helped [3]).GoesWell divisor 3 [(note, 1)] ∧ ¬ (Practice.mk helped [3, 4]).GoesWell divisor 3 [(note, 1)] := by decide +kernel

/-- Two ways of answering, each held back beside a mark of its own (21 and 22 beside the question, 20). A learner who holds back the first way
everywhere still answers every question by the second. Practice shows it anyway, because the first way never gets used where it belongs. -/
def ways_ : Subject Nat (Option Nat) where
  page | none => [((0, 0), 20)] | some mark => [((0, 0), 20), ((0, 1), mark)]
  right _ page := page.at (0, 2) = some 1 ∨ page.at (0, 3) = some 1
def way (row : Int) : Step Nat := ⟨[((0, 0), some (.mark 20)), ((0, 2), none), ((0, 3), none)], [], .write (0, row) (.mark 1)⟩
def held (row : Int) (mark : Nat) : Entry Nat := .limit ⟨way row, [((0, 1), some (.mark mark))]⟩
def both (mark : Nat) : Practice Nat (Option Nat) := ⟨[.step (way 2), .step (way 3), held 2 21, held 3 22], [none, some mark]⟩
theorem two_ways : (both 21).GoesWell ways_ 2 [] ∧ ¬ (both 21).GoesWell ways_ 2 [(held 2 21, 1)] ∧ ¬ (both 22).GoesWell ways_ 2 [(held 3 22, 1)] ∧
    ∀ question ∈ (both 21).questions, EndsWell (both 21).all [(held 2 21, 1)] (ways_.right question) 2 (ways_.start question) := by decide +kernel

/-- Using “0 × anything is 0” for both of these is no mistake. -/
def products : Subject Nat (Nat × Nat) where
  page | (a, b) => [((0, 0), a), ((0, 1), b)]
  right | (a, b), page => page.at (0, 2) = some (100 + a * b)
def product (a b : Nat) : Entry Nat := .step ⟨[((0, 0), some (.mark a)), ((0, 1), some (.mark b))], [], .write (0, 2) (.mark (100 + a * b))⟩
theorem zeros : Survives products 2 [⟨[product 0 3, product 0 4], [(0, 3), (0, 4)]⟩] [(product 0 3, 1), (product 0 4, 1)] := by decide +kernel

/-- Two gaps that hide each other. 7 + 8 is held back beside 20 and 21 together, where something else is wanted. Someone who looks only at the 7, and
holds back beside 20 alone, passes this practice. The practice isn't enough, because they get 7 + 3 wrong when there is no 20. -/
def hidden : Subject Nat (List Nat) where
  page marks := marks.zipIdx.map fun (mark, place) => ((0, (place : Int)), mark)
  right marks page := page.at (0, 9) = some (match marks with | [7, 8] => 115 | [7, 8, 20, 21] => 200 | _ => 110)
def sum : Step Nat := ⟨[((0, 0), some (.mark 7)), ((0, 1), some (.mark 8))], [], .write (0, 9) (.mark 115)⟩
def other (place : Int) (mark answer : Nat) : Entry Nat := .step ⟨[((0, place), some (.mark mark))], [], .write (0, 9) (.mark answer)⟩
def masked : Practice Nat (List Nat) :=
  ⟨[.step sum, .limit ⟨sum, [((0, 2), some (.mark 20)), ((0, 3), some (.mark 21))]⟩, other 1 3 110, other 3 21 200], [[7, 8], [7, 3, 20], [7, 8, 20, 21]]⟩
theorem not_ready : ¬ Ready hidden 3 masked.all [masked] [[7, 3]] := fun ready => by
  have := ready.2 [(.step sum, 1), (.limit ⟨sum, [((0, 2), some (.mark 20)), ((0, 3), some (.mark 21))]⟩, 2)] (by decide +kernel)
  revert this; decide +kernel

/-- A practice that can't be done with the rules as stated covers nothing. -/
theorem impossible : ¬ Ready sums 2 [fact 7 8] [⟨[fact 7 8], [(7, 8), (2, 3)]⟩] four := fun ready => absurd ready.1 (by decide +kernel)

/-- “Not beside 20” and “not beside 21” for the same exception. Neither covers for the other: the practice makes both necessary. -/
def exception : Subject Nat Bool where
  page | true => [((0, 0), 7), ((0, 1), 20), ((0, 2), 21)] | false => [((0, 0), 7)]
  right beside page := page.at (0, 3) = some (if beside then 2 else 1)
def seven : Step Nat := ⟨[((0, 0), some (.mark 7))], [], .write (0, 3) (.mark 1)⟩
def beside_ (place : Int) (mark : Nat) : Entry Nat := .limit ⟨seven, [((0, place), some (.mark mark))]⟩
def excepted : Practice Nat Bool := ⟨[.step seven, beside_ 1 20, beside_ 2 21, .step ⟨[((0, 1), some (.mark 20))], [], .write (0, 3) (.mark 2)⟩], [true, false]⟩
theorem two_limits : Survives exception 2 [excepted] [] ∧
    ∀ look ∈ [(beside_ 1 20, 0), (beside_ 1 20, 1), (beside_ 2 21, 0), (beside_ 2 21, 1)], ¬ Survives exception 2 [excepted] [look] := by decide +kernel

/-- A note that saves work for 3, and is wasted for 4. After pages of 3 and pages of 4, never mixed, a learner may still write it for both. They get every
answer right, but the tasks take them more work than the DAG claims, so the DAG isn't ready. -/
theorem wasted : ¬ Ready divisor 3 helped [⟨helped, [3]⟩, ⟨helped, [4]⟩] [3, 4] := fun ready => by
  have := ready.2 [(note, 1)] (by decide +kernel)
  revert this; decide +kernel

#print axioms mixed
#print axioms one_at_a_time
#print axioms not_ready
#print axioms wasted
end Ink.PracticeExamples
