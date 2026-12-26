import Init

/-! Counting prefix-incomparable visit sequences over a finite program list. -/

set_option autoImplicit false

namespace VisitBound

variable {Program : Type}

private def wordsOfLength (alphabet : List Program) : Nat → List (List Program)
  | 0 => [[]]
  | length + 1 =>
    alphabet.flatMap fun program => (wordsOfLength alphabet length).map (List.cons program)

private theorem wordsOfLength_length (alphabet : List Program) (length : Nat) :
    (wordsOfLength alphabet length).length = alphabet.length ^ length := by
  induction length with
  | zero => rfl
  | succ length ih =>
    simp only [wordsOfLength, List.length_flatMap, List.length_map, ih,
      List.map_const', List.sum_replicate_nat, Nat.pow_succ, Nat.mul_comm]

private theorem mem_wordsOfLength {alphabet word : List Program}
    (allowed : word ⊆ alphabet) : word ∈ wordsOfLength alphabet word.length := by
  induction word with
  | nil => simp [wordsOfLength]
  | cons program rest ih =>
    refine List.mem_flatMap.mpr ⟨program, allowed (List.mem_cons_self ..), ?_⟩
    exact List.mem_map.mpr ⟨rest, ih (fun _ present => allowed (List.mem_cons_of_mem _ present)), rfl⟩

private theorem prefix_of_common_extension {first second extension : List Program}
    (firstPrefix : first.IsPrefix extension) (secondPrefix : second.IsPrefix extension)
    (ordered : first.length ≤ second.length) : first.IsPrefix second := by
  have firstTake := List.prefix_iff_eq_take.mp firstPrefix
  have secondTake := List.prefix_iff_eq_take.mp secondPrefix
  apply List.prefix_iff_eq_take.mpr
  rw [secondTake, List.take_take, Nat.min_eq_left ordered]
  exact firstTake

/-- Padding to the length bound injects the given list into the words of that length. -/
theorem length_le_power {alphabet : List Program} {words : List (List Program)} {bound : Nat}
    (nonempty : alphabet ≠ [])
    (incomparable : words.Pairwise (fun first second =>
      ¬ first.IsPrefix second ∧ ¬ second.IsPrefix first))
    (allowed : ∀ word ∈ words, word ⊆ alphabet)
    (bounded : ∀ word ∈ words, word.length ≤ bound) :
    words.length ≤ alphabet.length ^ bound := by
  cases alphabet with
  | nil => exact (nonempty rfl).elim
  | cons program otherPrograms =>
    let pad := fun word : List Program => word ++ List.replicate (bound - word.length) program
    have distinct : (words.map pad).Nodup := by
      apply incomparable.map
      intro first second unrelated equal
      have firstPrefix : first.IsPrefix (pad first) := List.prefix_append ..
      have secondPrefix : second.IsPrefix (pad first) := equal ▸ List.prefix_append ..
      rcases Nat.le_total first.length second.length with ordered | ordered
      · exact unrelated.1 (prefix_of_common_extension firstPrefix secondPrefix ordered)
      · exact unrelated.2 (prefix_of_common_extension secondPrefix firstPrefix ordered)
    have covered : words.map pad ⊆ wordsOfLength (program :: otherPrograms) bound := by
      intro padded present
      obtain ⟨word, wordPresent, rfl⟩ := List.mem_map.mp present
      have paddedLength : (pad word).length = bound := by
        simp only [pad, List.length_append, List.length_replicate]
        exact Nat.add_sub_of_le (bounded word wordPresent)
      rw [← paddedLength]
      apply mem_wordsOfLength
      intro letter letterPresent
      rcases List.mem_append.mp letterPresent with inWord | inPadding
      · exact allowed word wordPresent inWord
      · rw [List.eq_of_mem_replicate inPadding]
        exact List.mem_cons_self ..
    simpa only [List.length_map, wordsOfLength_length] using distinct.length_le_of_subset covered

private theorem succ_le_two_pow (exponent : Nat) : exponent + 1 ≤ 2 ^ exponent := by
  induction exponent with
  | zero => decide
  | succ exponent ih =>
    rw [Nat.pow_succ]
    omega

/-- Charging alphabet size minus one per visit bounds the number of words by a power of two. -/
theorem length_le_binary_power {alphabet : List Program} {words : List (List Program)}
    {bound : Nat} (nonempty : alphabet ≠ [])
    (incomparable : words.Pairwise (fun first second =>
      ¬ first.IsPrefix second ∧ ¬ second.IsPrefix first))
    (allowed : ∀ word ∈ words, word ⊆ alphabet)
    (bounded : ∀ word ∈ words, (alphabet.length - 1) * word.length ≤ bound) :
    words.length ≤ 2 ^ bound := by
  cases maximum : (words.map List.length).max? with
  | none =>
    have empty : words = [] := by simpa using List.max?_eq_none_iff.mp maximum
    simp [empty]
  | some longest =>
    obtain ⟨attained, upperBound⟩ := List.max?_eq_some_iff.mp maximum
    obtain ⟨word, present, wordLength⟩ := List.mem_map.mp attained
    have charged : (alphabet.length - 1) * longest ≤ bound := wordLength ▸ bounded word present
    have alphabetBound : alphabet.length ≤ 2 ^ (alphabet.length - 1) := by
      have positive : 0 < alphabet.length := List.length_pos_iff.mpr nonempty
      have lengthEq : alphabet.length - 1 + 1 = alphabet.length := by omega
      simpa only [lengthEq] using succ_le_two_pow (alphabet.length - 1)
    calc
      words.length ≤ alphabet.length ^ longest :=
        length_le_power nonempty incomparable allowed
          (fun word present => upperBound _ (List.mem_map.mpr ⟨word, present, rfl⟩))
      _ ≤ (2 ^ (alphabet.length - 1)) ^ longest := Nat.pow_le_pow_left alphabetBound longest
      _ = 2 ^ ((alphabet.length - 1) * longest) := (Nat.pow_mul ..).symm
      _ ≤ 2 ^ bound := Nat.pow_le_pow_right Nat.zero_lt_two charged

end VisitBound
