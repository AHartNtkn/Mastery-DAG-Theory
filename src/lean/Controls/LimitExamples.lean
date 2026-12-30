import Better

/-! What "don't use this rule here" takes, and a flaw in how it is counted that remains. Which article goes with a French noun: a learner who sees *table* writes *la* in front of it.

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

/-- "Not *le* with *table*" takes more than "*table*: *la*", because the learner also has to notice that *le* has come to mind. So false rules and what not to do take more than the facts. -/
theorem not_cheaper : apart [notAt 0 101] = 12 ∧ apart [.step (fact 1)] = 6 ∧ apart (facts 12) = 72 ∧ apart (lies 12) = 204 := by decide +kernel

/-- "*le* with everything" and one exception take less effort than the facts for twelve nouns. -/
theorem default_pays : apart (steps [anything 0, fact 1] ++ [notAt 0 0, notAt 0 1, notAt 0 101]) = 48 := by decide +kernel

/-- "*le* with everything" and this many exceptions among the nouns. -/
def exceptions (count : Nat) : List (Entry Nat) := steps [anything 0] ++ [notAt 0 0, notAt 0 1] ++ (List.range count).flatMap fun noun => [notAt 0 (101 + 2 * noun), .step (fact (2 * noun + 1))]

/-! It takes less effort than 100 facts up to 31 exceptions. But an exception has a higher load than a fact, so it is no longer better if nothing else has that load. -/

#guard apart (facts 100) = 600 ∧ apart (exceptions 31) = 588 ∧ apart (exceptions 32) = 606
#guard load [] (facts 100) = 2 ∧ load [] (exceptions 1) = 3

/-! An exception before its rule. The learner recognizes an irregular verb by its letters 1 to 5 and notes 6 under it. Next to any note goes the ending 7, but not next to a 6. -/

def notice : Step Nat := ⟨(List.range 5).map fun place => (List.replicate place (.beside .on .level), some (.mark (place + 1))), [], .write [.beside .level .on] (.mark 6)⟩
def ending : Step Nat := ⟨[([], some (.name 0))], [], .write [.beside .on .level] (.mark 7)⟩
def stop : Limit Nat := ⟨ending, [([], some (.mark 6))]⟩

/-- An exception that is taught first ties with one that is taught last. -/
theorem early_ties : effort [] [.limit stop] + effort [.limit stop] (steps [notice, ending]) = effort [] (steps [notice, ending]) + effort (steps [notice, ending]) [.limit stop] := by
  decide +kernel

/-! Now the article also depends on a sign beside the noun: 10 says that it is definite, 11 that it is not. A fact goes by both, but "not *le* with *table*" goes by the noun alone. An author could
teach all four articles for everything, and then where not to write them. A second sign makes it eight words, and then this takes less than the facts. -/

/-- The first sign is to the right of the noun and the second one below it. -/
def beside (sign : Nat) : Path := [if sign = 0 then .beside .on .level else .beside .level .on]

/-- Which of two values a sign has in this case. The cases are numbered. -/
def value (case sign : Nat) : Nat := case / 2 ^ sign % 2

def signed (signs noun case : Nat) : Step Nat :=
  ⟨([], some (.mark (100 + noun))) :: (List.range signs).map fun sign => (beside sign, some (.mark (10 + 2 * sign + value case sign))), [], .write front (.mark (2 * case + noun % 2))⟩

def signedFacts (signs count : Nat) : List (Entry Nat) := steps ((List.range count).flatMap fun noun => (List.range (2 ^ signs)).map (signed signs noun))

/-- All the words with everything. Then not with a word or a sign, not beside the wrong sign, and not with the wrong noun. -/
def signedLies (signs count : Nat) : List (Entry Nat) :=
  let words := List.range (2 * 2 ^ signs)
  steps (words.map anything) ++ words.flatMap (fun word => (words ++ (List.range (2 * signs)).map (10 + ·)).map (notAt word)) ++
    words.flatMap (fun word => (List.range signs).map fun sign => .limit ⟨anything word, [(beside sign, some (.mark (10 + 2 * sign + (1 - value (word / 2) sign))))]⟩) ++
    (List.range count).flatMap fun noun => (List.range (2 ^ signs)).map fun case => notAt (2 * case + 1 - noun % 2) (100 + noun)

/-- What a learner of all this can write first at a noun with its signs. -/
def writes (all : List (Entry Nat)) (signs noun case : Nat) : List (Doing Nat) :=
  (choices all ⟨((0, 0), 100 + noun) :: (List.range signs).map (fun (sign : Nat) => (if sign = 0 then (1, 0) else (0, 1), 10 + 2 * sign + value case sign)), []⟩).map (·.step.does)

def alike (signs : Nat) : Bool := (List.range 4).all fun noun => (List.range (2 ^ signs)).all fun case =>
  writes (signedLies signs 4) signs noun case = [(signed signs noun case).does] ∧ writes (signedFacts signs 4) signs noun case = [(signed signs noun case).does]

#guard alike 1 ∧ alike 2

/-! With one sign the facts take less, whether each thing is a skill of its own or all of it is one skill. -/

#guard apart (signedFacts 1 100) = 2400 ∧ apart (signedLies 1 100) = 2792
#guard effort [] (signedFacts 1 100) = 42200 ∧ effort [] (signedLies 1 100) = 56384

/-! With two signs a flaw remains. If each thing is a skill of its own, the false rules still take less. -/

#guard apart (signedFacts 2 100) = 8000 ∧ apart (signedLies 2 100) = 6320
#guard effort [] (signedFacts 2 100) = 167600 ∧ effort [] (signedLies 2 100) = 276200

/-! It also remains with one sign that is two squares away. A fact then takes 15 to use and "not *le* with *table*" still 12, although it has a load of 3 like the fact. -/

def farFact : Step Nat := ⟨[([], some (.mark 101)), ([.beside .on .level, .beside .on .level], some (.mark 10))], [], .write front (.mark 1)⟩

#guard (Entry.step farFact).use = 15 ∧ (Entry.step farFact).load = 3 ∧ (notAt 0 101).use = 12 ∧ (notAt 0 101).load = 3

end Ink.LimitExamples
