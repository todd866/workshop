import Mathlib
namespace ActionMark
open Finset Real

-- Sum of cross terms for a length-n observation, including the n diagonal terms.
theorem kernelMass (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, if i = j then (1:ℝ) else 0) = n := by
  apply Eq.trans (b := ∑ _i ∈ range n, (1:ℝ))
  · apply sum_congr rfl
    intro i hi
    simp [hi]
  simp

theorem pairBound (n : ℕ) (D : ℕ → ℝ) (ε : ℝ)
    (late : ∀ k, 0 < k → k < n → -ε ≤ D k) :
    n*D 0 - (n:ℝ)*(n-1:ℝ)*ε ≤
      ∑ i ∈ range n, ∑ j ∈ range n, D (Nat.dist i j) := by
  have h : (∑ i ∈ range n, ∑ j ∈ range n,
      ((if i = j then (1:ℝ) else 0)*(D 0+ε)-ε)) ≤
      ∑ i ∈ range n, ∑ j ∈ range n, D (Nat.dist i j) := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    by_cases he : i = j
    · simp [he]
    simp only [ite_eq_right he, zero_mul, zero_sub]
    apply late <;> unfold Nat.dist <;> omega
  simp only [sum_sub_distrib, ← sum_mul, kernelMass, sum_const, card_range,
    nsmul_eq_mul] at h
  linarith

theorem chord (A x : ℝ) (hx : |x| ≤ A) (ha : A < 2*π) :
    (1-A/(2*π))*|x| ≤ π*|sin (x/2)| := by
  have px := abs_nonneg x
  have hπ := pi_pos
  have s : 0 ≤ |x|/2 := by positivity
  have w : |x|/2 ≤ π := by linarith
  have e : |sin (x/2)| = sin (|x|/2) := by
    have t := sin_nonneg_of_nonneg_of_le_pi s w
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h] at t ⊢
      exact abs_of_nonneg t
    · rw [abs_of_nonpos h, neg_div, sin_neg] at t ⊢
      exact abs_of_nonpos (by linarith)
  rw [e]
  by_cases h : |x|/2 ≤ π/2
  · have f := mul_le_mul_of_nonneg_left (Real.mul_le_sin s h) hπ.le
    have v : π*(2/π*(|x|/2)) = |x| := by field_simp
    rw [v] at f
    apply le_trans _ f
    exact mul_le_of_le_one_left px (sub_le_self _ (div_nonneg (px.trans hx) (by positivity)))
  · have f := mul_le_mul_of_nonneg_left
      (Real.mul_le_sin (sub_nonneg.mpr w) (show π-|x|/2 ≤ π/2 by linarith)) hπ.le
    rw [sin_pi_sub, show π*(2/π*(π-|x|/2)) = 2*π-|x| by field_simp] at f
    apply le_trans _ f
    rw [sub_mul, one_mul, div_mul_eq_mul_div, sub_le_iff_le_add]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hx px, sq_nonneg (2*π-|x|)]

theorem point (x A K L loss : ℝ) (gap : A < 2*π) (hx : |x| ≤ A)
    (hk : 0 ≤ K) (hl : loss ≤ L^2*x^2/2)
    (geo : K*sin (x/2)^2 ≤ 1) :
    (1-A/(2*π))^2*(loss*K) ≤ L^2*π^2/2 := by
  have h := chord A x hx gap
  have b := pow_le_pow_left₀ (show 0 ≤ (1-A/(2*π))*|x| from
    mul_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr gap.le)) (abs_nonneg _)) h 2
  rw [mul_pow, sq_abs, mul_pow π, sq_abs] at b
  calc
    _ ≤ (1-A/(2*π))^2*(L^2*x^2/2*K) := by gcongr
    _ = L^2/2*((1-A/(2*π))^2*x^2)*K := by ring
    _ ≤ L^2/2*(π^2*sin (x/2)^2)*K := by gcongr
    _ = (L^2*π^2/2)*(K*sin (x/2)^2) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) geo

theorem finite (n : ℕ) (D : ℕ → ℝ) (ε C : ℝ) (hn : 0 < n)
    (late : ∀ k, 0 < k → k < n → -ε ≤ D k)
    (cap : (∑ i ∈ range n, ∑ j ∈ range n, D (Nat.dist i j)) ≤ C) :
    D 0 ≤ C/n + (n-1:ℝ)*ε := by
  have h := (pairBound n D ε late).trans cap
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  rw [← sub_le_iff_le_add, le_div_iff₀ pos]
  linarith

theorem noRecord (D : ℕ → ℝ) (C : ℝ) (initial : 0 ≤ D 0)
    (late : ∀ k, 0 < k → D k = 0)
    (cap : ∀ n : ℕ, 0 < n → (∑ i ∈ range n, ∑ j ∈ range n, D (Nat.dist i j)) ≤ C) :
    D 0 = 0 := by
  by_contra h
  have d := lt_of_le_of_ne initial (Ne.symm h)
  obtain ⟨n,hn⟩ := exists_nat_gt (max (C/D 0) 0)
  obtain ⟨b, e⟩ := max_lt_iff.mp hn
  have ne : 0 < n := by exact_mod_cast e
  have v := finite n D 0 C ne (fun k hk _ => by rw [late k hk]; simp) (cap n ne)
  rw [mul_zero, add_zero, le_div_iff₀ e] at v
  rw [div_lt_iff₀ d] at b
  linarith

theorem marker (w t : ℝ) (h : 0 < w) (g : w < 1) (ht : t < 1) :
    0 < 2*w*(1-w)*(1-t) := by
  have := sub_pos.mpr g
  have := sub_pos.mpr ht
  positivity

theorem hidden (u v t : ℝ) (zero : v = 0) :
    u^2+v^2+2*t*u*v = (u+v)^2 := by rw [zero]; ring

theorem average {ι : Type} [Fintype ι] (p : ι → ℝ) (f : ι → ι → ℝ)
    (C : ℝ) (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (h : ∀ i j, f i j ≤ C) :
    (∑ i, p i * ∑ j, p j * f i j) ≤ C := by
  have one (g : ι → ℝ) (b : ∀ i, g i ≤ C) : ∑ i, p i*g i ≤ C := by
    calc
      _ ≤ ∑ i, p i*C := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (b i) (hp i)
      _ = C := by rw [← sum_mul, mass, one_mul]
  exact one _ (fun i => one _ (h i))

theorem delay (R M F N P : ℝ) (m : 2*M=R*(1-N^2)) (f : 2*F=R*(1-P^2))
    (n : 0 < N) (p : 0 < P) :
    R/N-R/P = 2*(M-F)/(N*P*(N+P)) := by
  field_simp
  nlinarith

theorem markerSpread (u v : ℝ) :
    (u-v)^2=2*((u^2+v^2)/2-u*v) := by ring

end ActionMark
