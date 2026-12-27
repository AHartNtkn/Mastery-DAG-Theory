import InkLcm

/-! Soundness and the advance bound for merging the two streams of multiples. -/

set_option autoImplicit false

namespace Grade4.InkLcm

structure Counters (a b : Nat) where
  left : Nat
  right : Nat
  leftPositive : 0 < left
  rightPositive : 0 < right
  leftBound : left ≤ Nat.lcm a b / a
  rightBound : right ≤ Nat.lcm a b / b

theorem coefficient_positive {d n : Nat} (positive : 0 < n) (divides : d ∣ n) :
    0 < n/d := by
  have eq := Nat.div_mul_cancel divides
  cases h : n/d
  · simp [h] at eq
    omega
  · omega

def startCounters {a b : Nat} (aPos : 0 < a) (bPos : 0 < b) : Counters a b :=
  let positive := Nat.lcm_pos aPos bPos
  ⟨1,1,by decide,by decide,coefficient_positive positive (Nat.dvd_lcm_left a b),
    coefficient_positive positive (Nat.dvd_lcm_right a b)⟩

def Counters.leftValue {a b : Nat} (p : Counters a b) : Nat := p.left*a
def Counters.rightValue {a b : Nat} (p : Counters a b) : Nat := p.right*b

def Counters.remaining {a b : Nat} (p : Counters a b) : Nat :=
  Nat.lcm a b / a - p.left + (Nat.lcm a b / b - p.right)

theorem Counters.values_le {a b : Nat} (p : Counters a b) :
    p.leftValue ≤ Nat.lcm a b ∧ p.rightValue ≤ Nat.lcm a b := by
  constructor
  · simpa only [leftValue,Nat.div_mul_cancel (Nat.dvd_lcm_left a b)] using Nat.mul_le_mul_right a p.leftBound
  · simpa only [rightValue,Nat.div_mul_cancel (Nat.dvd_lcm_right a b)] using Nat.mul_le_mul_right b p.rightBound

theorem Counters.equal_is_lcm {a b : Nat} (aPos : 0 < a) (p : Counters a b)
    (equal : p.leftValue = p.rightValue) : p.leftValue = Nat.lcm a b := by
  have positive : 0 < p.leftValue := Nat.mul_pos p.leftPositive aPos
  have leftDivides : a ∣ p.leftValue := ⟨p.left,Nat.mul_comm _ _⟩
  have rightDivides : b ∣ p.leftValue := ⟨p.right,equal.trans (Nat.mul_comm _ _)⟩
  exact Nat.le_antisymm p.values_le.1 (Nat.le_of_dvd positive (Nat.lcm_dvd leftDivides rightDivides))

def Counters.advanceLeft {a b : Nat} (p : Counters a b) (smaller : p.leftValue < p.rightValue) :
    Counters a b := by
  have available : p.left < Nat.lcm a b / a := by
    by_cases h : p.left = Nat.lcm a b / a
    · have filled : p.leftValue = Nat.lcm a b := by
        unfold leftValue
        rw [h,Nat.div_mul_cancel (Nat.dvd_lcm_left _ _)]
      have := p.values_le.2
      omega
    · have := p.leftBound
      omega
  exact ⟨p.left+1,p.right,by omega,p.rightPositive,by omega,p.rightBound⟩

def Counters.advanceRight {a b : Nat} (p : Counters a b) (smaller : p.rightValue < p.leftValue) :
    Counters a b := by
  have available : p.right < Nat.lcm a b / b := by
    by_cases h : p.right = Nat.lcm a b / b
    · have filled : p.rightValue = Nat.lcm a b := by
        unfold rightValue
        rw [h,Nat.div_mul_cancel (Nat.dvd_lcm_right _ _)]
      have := p.values_le.1
      omega
    · have := p.rightBound
      omega
  exact ⟨p.left,p.right+1,p.leftPositive,by omega,p.leftBound,by omega⟩

theorem Counters.advanceLeft_rank {a b : Nat} (p : Counters a b) (smaller : p.leftValue < p.rightValue) :
    (p.advanceLeft smaller).remaining+1 = p.remaining := by
  have bound := (p.advanceLeft smaller).leftBound
  change p.left+1 ≤ Nat.lcm a b / a at bound
  unfold remaining advanceLeft
  simp
  omega

theorem Counters.advanceRight_rank {a b : Nat} (p : Counters a b) (smaller : p.rightValue < p.leftValue) :
    (p.advanceRight smaller).remaining+1 = p.remaining := by
  have bound := (p.advanceRight smaller).rightBound
  change p.right+1 ≤ Nat.lcm a b / b at bound
  unfold remaining advanceRight
  simp
  omega

/-- Every advance uses one unit of this budget. The final equality test does
not generate another worksheet band. -/
theorem advance_budget {a b : Nat} (aPos : 0 < a) (bPos : 0 < b) :
    (startCounters aPos bPos).remaining = Nat.lcm a b / a + Nat.lcm a b / b - 2 := by
  have aBound := (startCounters aPos bPos).leftBound
  have bBound := (startCounters aPos bPos).rightBound
  change 1 ≤ Nat.lcm a b / a at aBound
  change 1 ≤ Nat.lcm a b / b at bBound
  simp [Counters.remaining,startCounters]
  omega

end Grade4.InkLcm
