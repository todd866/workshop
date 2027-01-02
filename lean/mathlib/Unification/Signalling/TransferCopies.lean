import Unification.Signalling.TransferScarcity

/-! Diminishing marginal returns of independent signal copies under no false alarms:
    with benefit `B(p) = a * p + b * p^2` and `n` copies giving `p = 1 - 2^(-n) = (d - 1) / d`
    where `d = 2^n`, the cleared marginal benefit numerator is `2 * d * (a + 2 * b) - 3 * b`,
    and marginal net gain stays negative forever after `d` once `a + 2 * b < 2 * c * d`
    for `0 ≤ b` and positive per-copy cost `0 < c`. -/
namespace Unification.Signalling.TransferCopies

open Unification.Signalling.TransferScarcity

/-- Denominator `d = 2^n` for `n` copies (`p = 1 - 2^(-n) = (d - 1) / d`). -/
def pow2 : Nat → Int
  | 0 => 1
  | n + 1 => 2 * pow2 n

theorem pow2_zero : pow2 0 = 1 := rfl

theorem pow2_succ (n : Nat) : pow2 (n + 1) = 2 * pow2 n := rfl

theorem pow2_pos (n : Nat) : 0 < pow2 n := by
  induction n with
  | zero => rw [pow2_zero]; omega
  | succ n ih => rw [pow2_succ]; omega

theorem pow2_mono {n m : Nat} (h : n ≤ m) : pow2 n ≤ pow2 m := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    rw [hn]
    omega
  | succ m ih =>
    by_cases hnm : n = m + 1
    · rw [hnm]
      omega
    · have hle : pow2 n ≤ pow2 m := ih (by omega)
      have hpos : 0 < pow2 m := pow2_pos m
      rw [pow2_succ]
      omega

theorem nat_lt_pow2 (n : Nat) : (n : Int) < pow2 n := by
  induction n with
  | zero => rw [pow2_zero]; omega
  | succ n ih =>
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast, pow2_succ]
    have hpos := pow2_pos n
    omega

theorem exists_lt_pow2 (M : Int) : ∃ n : Nat, M < pow2 n := by
  cases M with
  | ofNat k =>
    have hk := nat_lt_pow2 k
    exact ⟨k, by omega⟩
  | negSucc k =>
    exact ⟨0, by rw [pow2_zero]; omega⟩

/-- Cleared benefit `d^2 * B((d - 1) / d)` for `B(p) = a * p + b * p^2` at `p = (d - 1) / d`. -/
def copyBenefit (a b d : Int) : Int :=
  blindPotential a b (d - 1) d

theorem copyBenefit_one (a b : Int) :
    copyBenefit a b 1 = 0 := by
  unfold copyBenefit blindPotential
  grind

theorem copyBenefit_scale_two (a b d : Int) :
    blindPotential a b (2 * (d - 1)) (2 * d) = 4 * copyBenefit a b d := by
  unfold copyBenefit blindPotential
  grind

/-- Cleared marginal benefit numerator `(B(next) - B(now)) * 4 * d^2` from `p = (d - 1) / d`
    to `p_next = (2 * d - 1) / (2 * d)`. -/
def marginalBenefitNum (a b d : Int) : Int :=
  copyBenefit a b (2 * d) - 4 * copyBenefit a b d

theorem marginalBenefitNum_eq_blind_diff (a b d : Int) :
    marginalBenefitNum a b d =
      blindPotential a b (2 * d - 1) (2 * d) -
      blindPotential a b (2 * (d - 1)) (2 * d) := by
  unfold marginalBenefitNum copyBenefit blindPotential
  grind

theorem marginalBenefitNum_eq (a b d : Int) :
    marginalBenefitNum a b d = 2 * d * (a + 2 * b) - 3 * b := by
  unfold marginalBenefitNum copyBenefit blindPotential
  grind

theorem marginalBenefitNum_pow2 (a b : Int) (n : Nat) :
    copyBenefit a b (pow2 (n + 1)) - 4 * copyBenefit a b (pow2 n) =
      2 * pow2 n * (a + 2 * b) - 3 * b := by
  rw [pow2_succ]
  exact marginalBenefitNum_eq a b (pow2 n)

/-- Cleared marginal net gain numerator `(B(next) - B(now) - c) * 4 * d^2`
    for per-copy cost `c`. -/
def marginalNetNum (a b c d : Int) : Int :=
  marginalBenefitNum a b d - 4 * d * d * c

theorem marginalNetNum_eq (a b c d : Int) :
    marginalNetNum a b c d = 2 * d * ((a + 2 * b) - 2 * c * d) - 3 * b := by
  unfold marginalNetNum marginalBenefitNum copyBenefit blindPotential
  grind

theorem marginalNetNum_neg_form (a b c d : Int) :
    -marginalNetNum a b c d = 2 * d * (2 * c * d - (a + 2 * b)) + 3 * b := by
  unfold marginalNetNum marginalBenefitNum copyBenefit blindPotential
  grind

theorem marginalNetNum_neg (a b c d : Int)
    (hb : 0 ≤ b) (hd : 0 < d) (h : a + 2 * b < 2 * c * d) :
    marginalNetNum a b c d < 0 := by
  have heq := marginalNetNum_neg_form a b c d
  have hterm : 0 < 2 * d * (2 * c * d - (a + 2 * b)) :=
    Int.mul_pos (by omega) (by omega)
  omega

theorem marginalNetNum_neg_forever (a b c d : Int)
    (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d) (h : a + 2 * b < 2 * c * d) :
    ∀ d' : Int, d ≤ d' → marginalNetNum a b c d' < 0 := by
  intro d' hdd'
  have hstep : 0 ≤ 2 * c * (d' - d) :=
    Int.mul_nonneg (by omega) (by omega)
  have hdiff : 2 * c * d' - 2 * c * d = 2 * c * (d' - d) := by grind
  exact marginalNetNum_neg a b c d' hb (by omega) (by omega)

theorem marginalNetNum_neg_from_copies (a b c : Int) (n : Nat)
    (hb : 0 ≤ b) (hc : 0 < c) (h : a + 2 * b < 2 * c * pow2 n) :
    ∀ m : Nat, n ≤ m → marginalNetNum a b c (pow2 m) < 0 := by
  intro m hnm
  exact marginalNetNum_neg_forever a b c (pow2 n) hb hc (pow2_pos n) h
    (pow2 m) (pow2_mono hnm)

/-- Cleared cumulative net payoff `d^2 * (B((d - 1) / d) - n * c)` at `n` copies (`d = 2^n`). -/
def copyNet (a b c : Int) (n : Nat) : Int :=
  copyBenefit a b (pow2 n) - pow2 n * pow2 n * ((n : Int) * c)

theorem copyNet_step (a b c : Int) (n : Nat) :
    copyNet a b c (n + 1) - 4 * copyNet a b c n =
      marginalNetNum a b c (pow2 n) := by
  unfold copyNet marginalNetNum marginalBenefitNum
  rw [pow2_succ]
  have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
  rw [hcast]
  grind

theorem copyNet_lt_after (a b c : Int) (n : Nat)
    (hb : 0 ≤ b) (hc : 0 < c) (h : a + 2 * b < 2 * c * pow2 n) :
    ∀ k : Nat, copyNet a b c (n + k + 1) <
      pow2 (k + 1) * pow2 (k + 1) * copyNet a b c n := by
  intro k
  induction k with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add]
    have hstep := copyNet_step a b c n
    have hneg := marginalNetNum_neg a b c (pow2 n) hb (pow2_pos n) h
    have h4 : pow2 1 * pow2 1 = 4 := rfl
    rw [h4]
    omega
  | succ k ih =>
    have hidx : n + (k + 1) + 1 = (n + k + 1) + 1 := by omega
    have hstep := copyNet_step a b c (n + k + 1)
    have hneg := marginalNetNum_neg_from_copies a b c n hb hc h (n + k + 1) (by omega)
    have hpow : pow2 (k + 1 + 1) * pow2 (k + 1 + 1) * copyNet a b c n =
        4 * (pow2 (k + 1) * pow2 (k + 1) * copyNet a b c n) := by
      rw [pow2_succ (k + 1)]
      grind
    rw [hidx, hpow]
    omega

theorem exists_negative_forever (a b c : Int) (hb : 0 ≤ b) (hc : 0 < c) :
    ∃ n : Nat, ∀ m : Nat, n ≤ m → marginalNetNum a b c (pow2 m) < 0 := by
  cases exists_lt_pow2 (a + 2 * b) with
  | intro n hn =>
    have hpos := pow2_pos n
    have hmul : 0 ≤ (2 * c - 1) * pow2 n := Int.mul_nonneg (by omega) (by omega)
    have hdiff : 2 * c * pow2 n - pow2 n = (2 * c - 1) * pow2 n := by grind
    exact ⟨n, marginalNetNum_neg_from_copies a b c n hb hc (by omega)⟩

end Unification.Signalling.TransferCopies
