import Effort
import Filling

/-! Splitting a skill can cost more. Rule `first` is used in a short question that also needs rule `second`, and in a long one that doesn't.
As one skill, both are learned on both questions. If `first` is learned on its own, only the long question is left for it. -/

set_option autoImplicit false

namespace Ink.Splitting

/-- The marks are numbers. The short question starts at 10, and the long one counts up to 10 from 0. -/
def subject : Subject Nat Bool where
  page long := if long then [((0, 0), 0)] else [((0, 0), 10), ((1, 1), 13)]
  right long last := if long then last.at (10, 1) = some 11 else last.at (0, 2) = some 12

/-- Counting on, one place at a time. -/
def counting : List (Entry Nat) := steps <| (List.range 10).map fun value => see [((0, 0), some value)] (1, 0) (value + 1)
def first : List (Entry Nat) := steps [see [((0, 0), some 10)] (0, 1) 11]
def second : List (Entry Nat) := steps [see [((0, 0), some 11), ((1, 0), some 13)] (0, 1) 12]

theorem together : Masters subject counting (first ++ second) 12 [(false, 1), (true, 1)] ∧
    learning subject counting (first ++ second) 12 [(false, 1), (true, 1)] = 14 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

theorem apart : Masters subject counting first 12 [(true, 1)] ∧ learning subject counting first 12 [(true, 1)] = 12 ∧
    Masters subject (counting ++ first) second 12 [(false, 1)] ∧ learning subject (counting ++ first) second 12 [(false, 1)] = 6 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-- The first rule can't be learned on the short question before the second. -/
theorem not_short : ¬ Masters subject counting first 12 [(false, 1), (true, 1)] := fun masters =>
  absurd (masters.ends (false, 1) (by decide)) (by decide +kernel)

end Ink.Splitting
