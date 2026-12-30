import Better

/-! What "don't use this rule here" takes, and a flaw in how it is counted. Which article goes with a French noun: a learner who sees *table* writes *la* in front of it.

A noun is any number from 100 on. An even one is masculine and an odd one feminine. The articles are 0 (*le*), 1 (*la*), 2 (*un*) and 3 (*une*). -/

set_option autoImplicit false

namespace Ink.LimitExamples

def front : Path := [.beside .back .level]

/-- "See this noun: write its article." -/
def fact (noun : Nat) : Step Nat := ⟨[([], some (.mark (100 + noun)))], [], .write front (.mark (noun % 2))⟩

/-- "Whatever you see, write this in front of it." -/
def anything (article : Nat) : Step Nat := ⟨[([], some (.name 0))], [], .write front (.mark article)⟩

/-- "Not with this." -/
def notAt (article mark : Nat) : Entry Nat := .limit ⟨anything article, [([], some (.mark mark))]⟩

/-- What everything here takes if each thing is a skill of its own, so that nothing else is new at the same time. No way to split it up takes less. -/
def apart (all : List (Entry Nat)) : Nat := (all.map fun entry => effort [] [entry]).sum

def facts (count : Nat) : List (Entry Nat) := steps ((List.range count).map fact)

/-- Two false rules, and what not to do: an article gets no article, and a noun doesn't get the wrong one. -/
def lies (count : Nat) : List (Entry Nat) := steps [anything 0, anything 1] ++ (List.range 2).flatMap (fun article => (List.range 2).map (notAt article)) ++
  (List.range count).map fun noun => notAt (1 - noun % 2) (100 + noun)

/-- "Not *le* with *table*" takes as much as "*table*: *la*". So false rules and what not to do take more than the facts, if each fact goes by the noun alone. -/
theorem not_cheaper : apart [notAt 0 101] = apart [.step (fact 1)] ∧ apart (facts 12) = 72 ∧ apart (lies 12) = 108 := by decide +kernel

/-- "*le* with everything" and one exception take much less than the facts. -/
theorem default_pays : apart (steps [anything 0, fact 1] ++ [notAt 0 0, notAt 0 1, notAt 0 101]) = 30 := by decide +kernel

/-! An exception before its rule. The learner recognizes an irregular verb by its letters 1 to 5 and notes 6 under it. Next to any note goes the ending 7, but not next to a 6. -/

def notice : Step Nat := ⟨(List.range 5).map fun place => (List.replicate place (.beside .on .level), some (.mark (place + 1))), [], .write [.beside .level .on] (.mark 6)⟩
def ending : Step Nat := ⟨[([], some (.name 0))], [], .write [.beside .on .level] (.mark 7)⟩
def stop : Limit Nat := ⟨ending, [([], some (.mark 6))]⟩

/-- An exception that is taught first ties with one that is taught last. -/
theorem early_ties : effort [] [.limit stop] + effort [.limit stop] (steps [notice, ending]) = effort [] (steps [notice, ending]) + effort (steps [notice, ending]) [.limit stop] := by
  decide +kernel

/-! The flaw. Now the article also depends on a sign beside the noun: 10 says that it is definite, 11 that it is not. A fact goes by both, but "not *le* with *table*" goes by the noun alone. So
teaching all four articles for everything, and then where not to write them, takes less than the facts. In truth the learner has all four in mind at each noun and holds three of them back. Nothing
counts that. It pays if the skills are cut this small. With everything in one skill it doesn't, because there are more limits than facts. -/

def signed (noun sign : Nat) : Step Nat := ⟨[([], some (.mark (100 + noun))), ([.beside .on .level], some (.mark (10 + sign)))], [], .write front (.mark (2 * sign + noun % 2))⟩

def signedFacts (count : Nat) : List (Entry Nat) := steps ((List.range count).flatMap fun noun => (List.range 2).map (signed noun))

/-- All four articles with everything. Then not with an article or a sign, not beside the wrong sign, and not with the wrong noun. -/
def signedLies (count : Nat) : List (Entry Nat) :=
  steps ((List.range 4).map anything) ++ (List.range 4).flatMap (fun article => [0, 1, 2, 3, 10, 11].map (notAt article)) ++
    (List.range 4).map (fun article => .limit ⟨anything article, [([.beside .on .level], some (.mark (11 - article / 2)))]⟩) ++
    (List.range count).flatMap fun noun => [0, 2].map fun article => notAt (article + 1 - noun % 2) (100 + noun)

/-- The articles that a learner of all this can write first at a noun with its sign. -/
def writes (all : List (Entry Nat)) (noun sign : Nat) : List (Doing Nat) := (choices all ⟨[((0, 0), 100 + noun), ((1, 0), 10 + sign)], []⟩).map (·.step.does)

#guard (List.range 4).all fun noun => (List.range 2).all fun sign => writes (signedLies 4) noun sign = [(signed noun sign).does] ∧ writes (signedFacts 4) noun sign = [(signed noun sign).does]

#guard apart (signedFacts 18) = 432 ∧ apart (signedLies 18) = 432
#guard apart (signedFacts 100) = 2400 ∧ apart (signedLies 100) = 1416
#guard effort [] (signedFacts 100) = 42200 ∧ effort [] (signedLies 100) = 55008

end Ink.LimitExamples
