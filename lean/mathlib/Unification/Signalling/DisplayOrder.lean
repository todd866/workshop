import Unification.CubeFourier

/-! Select a display rule by the separation of two noisy performances.
The chooser can choose any Boolean function of a finite uniform cue vector.
Price is per unit of total influence, in units of correlation difference. -/
noncomputable section
namespace Unification.Signalling.DisplayOrder
open Unification.CubeFourier
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def performance (a : ℝ) (f : (ι → Bool) → ℝ) :=
  E (fun x => f x * T a f x)

def net (a b c : ℝ) (f : (ι → Bool) → ℝ) :=
  performance a f - performance b f -
    c * ∑ S : Finset ι, fc f S ^ 2 * S.card

def score (a b c : ℝ) (k : ℕ) := a^k - b^k - c*k

theorem spectrum (a b c : ℝ) (f : (ι → Bool) → ℝ) :
    net a b c f = ∑ S : Finset ι, fc f S ^ 2 * score a b c S.card := by
  unfold net performance
  rw [plancherel, plancherel, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [fc_T, fc_T]
  unfold score
  ring

theorem attained (a b c : ℝ) (S : Finset ι) :
    net a b c (chi S) = score a b c S.card := by
  rw [spectrum]
  simp [fc_chi]

omit [Fintype ι] in
theorem boolean (S : Finset ι) : IsBoolean (chi S) := by
  intro x
  induction S using Finset.induction_on with
  | empty => simp [chi]
  | @insert i S hi ih =>
    simp only [chi, Finset.prod_insert hi] at *
    rcases ih with h | h <;> rw [h] <;> cases x i <;> simp [sgn]

theorem optimum (a b c : ℝ) :
    ∃ S : Finset ι, IsBoolean (chi S) ∧
      ∀ f : (ι → Bool) → ℝ, IsBoolean f → net a b c f ≤ net a b c (chi S) := by
  obtain ⟨S,_,hs⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset ι))
    (fun U => score a b c U.card) Finset.univ_nonempty
  refine ⟨S,boolean S,?_⟩
  intro f hf
  rw [attained, spectrum]
  calc
    _ ≤ ∑ U : Finset ι, fc f U ^ 2 * score a b c S.card :=
      Finset.sum_le_sum fun U h => mul_le_mul_of_nonneg_left (hs U h) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, sum_fc_sq_of_isBoolean hf, one_mul]

theorem step (a b c : ℝ) (k : ℕ) :
    score a b c k < score a b c (k+1) ↔
    c + (1-a)*a^k < (1-b)*b^k := by
  simp only [score, pow_succ, Nat.cast_add, Nat.cast_one]
  constructor <;> intro h <;> linarith

theorem floor_bound (t : ℝ) (hb : 0 ≤ 1-2*t) (k : ℕ) :
    1-2*t*k ≤ (1-2*t)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih hb
    nlinarith [mul_nonneg (sq_nonneg t) (Nat.cast_nonneg (α := ℝ) k)]

/-- For any finite target, sufficiently accurate performers with errors
in ratio two reward every extra cue through that target at zero price. -/
theorem escalation (t : ℝ) (ht : 0 < t) (hb : 2*t ≤ 1) (k : ℕ)
    (hk : 4*t*k < 1) :
    score (1-t) (1-2*t) 0 k < score (1-t) (1-2*t) 0 (k+1) := by
  rw [step]
  have ha : (1-t)^k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h : (1-t)^k < 2*(1-2*t)^k := by
    linarith [floor_bound t (by linarith) k]
  linarith [mul_lt_mul_of_pos_left h ht]

/-- The exact price threshold, for at least one available cue. -/
theorem priced (a b c : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1) :
    (∀ k : ℕ, score a b c k ≤ 0) ↔ a-b ≤ c := by
  constructor
  · intro h
    have h1 := h 1
    simp [score] at h1
    linarith
  · intro h k
    induction k with
    | zero => simp [score]
    | succ k ih =>
      have hpow := pow_le_pow_left₀ hb hab k
      have hone : b^k ≤ 1 := pow_le_one₀ hb (hab.trans ha)
      have diff : a^k*a - b^k*b ≤ (a^k-b^k) + (a-b) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr ha),
          mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hone)]
      simp only [score, pow_succ, Nat.cast_succ] at *
      linarith

#print axioms spectrum
#print axioms attained
#print axioms boolean
#print axioms optimum
#print axioms step
#print axioms floor_bound
#print axioms escalation
#print axioms priced
end Unification.Signalling.DisplayOrder
