import Better

/-! What "don't use this rule here" takes. Which article goes with a French noun: a learner who sees *table* writes *la* in front of it. Teaching two false rules and then what not to do must not
look cheaper than teaching the facts, and teaching an exception before its rule must not make the rule look easier.

A noun is any number from 100 on, and the article of an even number is 0 (*le*), of an odd one 1 (*la*). -/

set_option autoImplicit false

namespace Ink.LimitExamples

def front : Path := [.beside .back .level]

/-- "See this noun: write its article." -/
def fact (noun : Nat) : Step Nat := ⟨[([], some (.mark (100 + noun)))], [], .write front (.mark (noun % 2))⟩

/-- "Whatever you see, write this in front of it." -/
def anything (article : Nat) : Step Nat := ⟨[([], some (.name 0))], [], .write front (.mark article)⟩

/-- "Not with this." -/
def notAt (article mark : Nat) : Entry Nat := .limit ⟨anything article, [([], some (.mark mark))]⟩

def facts (count : Nat) : List (Entry Nat) := steps ((List.range count).map fact)

/-- What not to do: an article gets no article, and a noun doesn't get the wrong one. -/
def nots (count : Nat) : List (Entry Nat) := (List.range 2).flatMap (fun article => (List.range 2).map (notAt article)) ++ (List.range count).map fun noun => notAt (1 - noun % 2) (100 + noun)

/-- "Not *le* with *table*" takes as much as "*table*: *la*". -/
theorem not_cheaper : (notAt 0 101).least = (Entry.step (fact 1)).least := by decide +kernel

/-- With twelve nouns, two false rules and what not to do take 54 at the least, and the facts take 36. -/
theorem lies_dearer : least [] (steps [anything 0]) + least (steps [anything 0]) (steps [anything 1]) + least (steps [anything 0, anything 1]) (nots 12) = 54 ∧ least [] (facts 12) = 36 := by
  decide +kernel

/-- "*le* with everything" and one exception still take much less than the facts. -/
theorem default_pays : least [] (steps [anything 0]) + least (steps [anything 0]) [notAt 0 0, notAt 0 1, notAt 0 101] + least (steps [anything 0] ++ [notAt 0 0, notAt 0 1, notAt 0 101]) (steps [fact 1]) = 15 := by
  decide +kernel

/-! An exception before its rule. The learner recognizes an irregular verb by its letters 1 to 5 and notes 6 under it. Next to any note goes the ending 7, but not next to a 6. -/

def notice : Step Nat := ⟨(List.range 5).map fun place => (List.replicate place (.beside .on .level), some (.mark (place + 1))), [], .write [.beside .level .on] (.mark 6)⟩
def ending : Step Nat := ⟨[([], some (.name 0))], [], .write [.beside .on .level] (.mark 7)⟩
def stop : Limit Nat := ⟨ending, [([], some (.mark 6))]⟩

/-- The exception makes the ending no easier, whether it is taught before the rule or together with it. -/
theorem ending_same : (Entry.step ending).takes (fresh [.limit stop] (steps [notice, ending])) = 9 ∧ (Entry.step ending).takes (fresh [] (steps [notice, ending] ++ [.limit stop])) = 9 := by
  decide +kernel

/-- An exception that is taught first ties with one that is taught last. -/
theorem early_ties : effort [] [.limit stop] + effort [.limit stop] (steps [notice, ending]) = effort [] (steps [notice, ending]) + effort (steps [notice, ending]) [.limit stop] := by
  decide +kernel

end Ink.LimitExamples
