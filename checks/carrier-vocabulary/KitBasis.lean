import Mathlib

/-! Exchange of inherited binary directions and growth bounds for KIT_BASIS.md. -/
namespace KitBasis
open Finset

section Binary
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Exchange a column with a target that uses it. The coordinate is
taken in the old basis. Its kernel is fixed pointwise. -/
def exchange (f : V →ₗ[ZMod 2] ZMod 2) (v c : V) : V →ₗ[ZMod 2] V :=
  LinearMap.id + f.smulRight (v-c)

theorem swap_column (f : V →ₗ[ZMod 2] ZMod 2) (v c : V) (hc : f c = 1) :
    exchange f v c c = v := by simp [exchange, hc]

theorem fix_others (f : V →ₗ[ZMod 2] ZMod 2) (v c x : V) (hx : f x = 0) :
    exchange f v c x = x := by simp [exchange, hx]

theorem twice (f : V →ₗ[ZMod 2] ZMod 2) (v c : V) (h : f v = f c) :
    Function.Involutive (exchange f v c) := by
  intro x
  have a : f (v-c) = 0 := by simp [h]
  have b : f x + f x = 0 := by generalize f x = y; fin_cases y <;> decide
  change x + f x • (v-c) + f (x + f x • (v-c)) • (v-c) = x
  rw [map_add, map_smul, a, smul_zero, add_zero, add_assoc, ← add_smul, b, zero_smul, add_zero]

def replacement (f : V →ₗ[ZMod 2] ZMod 2) (v c : V) (h : f v = f c) : V ≃ₗ[ZMod 2] V :=
  LinearEquiv.ofInvolutive (exchange f v c) (twice f v c h)

omit [Module (ZMod 2) V] in
/-- A target with nonzero projection needs at least one summand
whose projection is nonzero, after zero coefficients are removed. -/
theorem touches {I W : Type} [AddCommGroup W] (p : V →+ W)
    (s : Finset I) (b : I → V) (h : p (∑ i ∈ s, b i) ≠ 0) :
    ∃ i ∈ s, p (b i) ≠ 0 := by
  by_contra! hall
  exact h (by rw [map_sum]; exact sum_eq_zero hall)
end Binary

section Estimate
/-- An exchange with a large enough score gap strictly increases growth. -/
theorem strict {rootA rootB x s₁ s₂ l u : ℝ} (hx : 0 < x)
    (hi : rootA ≤ 1 + x^2*(s₁+u)) (lo : 1 + x^2*(s₂-l) ≤ rootB)
    (gap : u+l < s₂-s₁) : rootA < rootB := by
  apply lt_of_le_of_lt hi
  apply lt_of_lt_of_le _ lo
  have h : s₁ + u < s₂ - l := by linarith
  exact add_lt_add_right (mul_lt_mul_of_pos_left h (sq_pos_of_pos hx)) _

theorem score_step {I : Type} [Fintype I] [DecidableEq I] (s : I → ℝ) (j : I) (v : ℝ) :
    (∑ i, Function.update s j v i) - (∑ i, s i) = v - s j := by
  rw [← sum_sub_distrib, sum_eq_single j]
  · simp
  · intro i _ ne
    simp [ne]
  · simp

theorem two_step {q δ g : ℝ} (hq : 0 ≤ q) (hg : 0 < g)
    (sep : g ≤ 1-q) (hd : 0 ≤ δ) :
    q/(1-q)*(1-δ/g) ≤ q/(1+δ-q) := by
  have a : 0 < 1-q := by linarith
  have b : 0 < 1+δ-q := by linarith
  field_simp
  nlinarith [mul_nonneg hq (mul_nonneg hd (show 0 ≤ 1+δ-q-g by linarith))]

theorem tail_power {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (h : x ≤ y)
    {d : ℕ} (hd : 4 ≤ d) : x^d ≤ (x/y)^4 * y^d := by
  calc
    x^d = (x/y)^d*y^d := by rw [← mul_pow, div_mul_cancel₀ _ hy.ne']
    _ ≤ _ := by
      have small : x/y ≤ 1 := (div_le_one hy).mpr h
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) small hd)
        (by positivity)
end Estimate

section Population
variable {I : Type} [Fintype I]
def act (A : I → I → ℝ) (v : I → ℝ) (i : I) := ∑ j, A i j*v j

theorem monotone (A : I → I → ℝ) (ha : ∀ i j, 0 ≤ A i j)
    {v w : I → ℝ} (h : ∀ i, v i ≤ w i) (i : I) :
    act A v i ≤ act A w i := by
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (ha i j)

theorem scale (A : I → I → ℝ) (v : I → ℝ) (c : ℝ) (i : I) :
    act A (fun j => c*v j) i = c*act A v i := by
  unfold act
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Componentwise bounds propagate to all descendants without a
diagonalization or convergence assumption. -/
theorem certificate (A : I → I → ℝ) (ha : ∀ i j, 0 ≤ A i j)
    (v : I → ℝ) {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u)
    (step : ∀ i, l*v i ≤ act A v i ∧ act A v i ≤ u*v i) (n : ℕ) (i : I) :
    l^n*v i ≤ ((act A)^[n] v) i ∧ ((act A)^[n] v) i ≤ u^n*v i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_succ, mul_assoc, mul_assoc]
    constructor
    · refine le_trans ?_ (monotone A ha (v := fun j => l^n*v j) (fun j => (ih j).1) i)
      rw [scale]
      exact mul_le_mul_of_nonneg_left (step i).1 (pow_nonneg hl n)
    · refine le_trans (monotone A ha (w := fun j => u^n*v j) (fun j => (ih j).2) i) ?_
      rw [scale]
      exact mul_le_mul_of_nonneg_left (step i).2 (pow_nonneg hu n)

/-- Any normalized positive left eigenvector inherits componentwise
growth bounds from a strictly positive test vector. -/
theorem projection (A : I → I → ℝ) (p v : I → ℝ) (r : ℝ)
    (h : ∀ j, ∑ i, p i * A i j = r * p j) :
    (∑ i, p i * act A v i) = r * ∑ i, p i * v i := by
  unfold act
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [← mul_assoc, ← sum_mul, h]

/-- The zero extension of the losing blocks' witnesses bounds the
stationary fraction of those blocks. The switching matrix is stochastic. -/
theorem leakage (A P : I → I → ℝ) (p v bad : I → ℝ)
    {r u e m : ℝ} (hp : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1)
    (he : 0 ≤ e) (hm : 0 < m) (gap : u < r)
    (hA : ∀ i, act A v i ≤ u * v i)
    (hP : ∀ i, act P v i ≤ 1)
    (low : ∀ i, m*bad i ≤ v i)
    (bal : r*(∑ i, p i*v i) = ∑ i, p i * (act A v i + e*act P v i)) :
    (∑ i, p i*bad i) ≤ e / ((r-u)*m) := by
  have h : r*(∑ i, p i*v i) ≤ u*(∑ i, p i*v i)+e := by
    rw [bal]
    calc
      _ ≤ ∑ i, p i * (u*v i + e*1) := by
        apply sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (add_le_add (hA i) (mul_le_mul_of_nonneg_left (hP i) he)) (hp i)
      _ = _ := by
        simp_rw [mul_add]
        rw [sum_add_distrib, ← sum_mul, norm, one_mul, mul_one, mul_sum]
        congr 1
        exact sum_congr rfl fun _ _ => by ring
  have l : m*(∑ i, p i*bad i) ≤ ∑ i, p i*v i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (low i) (hp i)
  rw [le_div_iff₀ (mul_pos (sub_pos.mpr gap) hm)]
  linarith [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr gap.le)]

theorem active_weight (p w : I → ℝ) (top g : ℝ) (off : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1)
    (hw : ∀ i, w i ≤ top - g*off i) :
    (∑ i, p i*w i) ≤ top - g*(∑ i, p i*off i) := by
  calc
    _ ≤ ∑ i, p i*(top-g*off i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (hp i)
    _ = _ := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, norm, one_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
end Population
end KitBasis
