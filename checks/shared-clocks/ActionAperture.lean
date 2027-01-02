import Mathlib
namespace ActionAperture
open Real Finset

-- Geometric alternating sum times the record length.
noncomputable def alt : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, r => (n+1 : ℝ) - r * alt n r

theorem altForm (r : ℝ) (n : ℕ) :
    (1+r)^2 * alt n r = (n:ℝ)*(1+r)+r*(1-(-r)^n) := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    rw [alt, pow_succ, Nat.cast_succ]
    linear_combination -r*ih

theorem alternating (r : ℝ) (n : ℕ) (hr : 0 ≤ r) (ht : r ≤ 1) :
    (n:ℝ)*(1-r)/2 ≤ 2*alt n r - n := by
  have e := altForm r n
  have b : (-r)^n ≤ 1 := by
    apply le_trans (le_abs_self _)
    rw [abs_pow, abs_neg, abs_of_nonneg hr]
    exact pow_le_one₀ hr ht
  have g : 0 ≤ (n:ℝ)*(1-r)^2*(1+r)/2 := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < (1+r)^2 by positivity)
  linarith [mul_nonneg hr (sub_nonneg.mpr b)]

theorem finiteBound (q a K n ε : ℝ) (ha : 0 < a)
    (floor : n*(q/(2*(1+q)) - (n-1)*ε) ≤ K) (cap : a*K ≤ 1) :
    n*(q/(2*(1+q)) - (n-1)*ε)*a ≤ 1 := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left floor ha.le).trans cap

theorem allTicks (A q : ℝ) (hq : 0 < q) (hA : 0 ≤ A)
    (h : ∀ n : ℕ, 0 < n → A < π →
      (n:ℝ)*(q/(2*(1+q)))*cos (A/2)^2 ≤ 1) : π ≤ A := by
  by_contra! ha
  have c : 0 < cos (A/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1/(q/(2*(1+q))*cos (A/2)^2))
  have pos : (0:ℝ) < n := lt_trans (by positivity) hn
  rw [div_lt_iff₀ (by positivity), ← mul_assoc] at hn
  exact (not_lt_of_ge (h n (by exact_mod_cast pos) ha)) hn

theorem binding (R N U M : ℝ) (hR : 0 < R)
    (u : U = R*(1-N)) (m : 2*M = R*(1-N^2)) :
    M = U-U^2/(2*R) := by
  rw [u, show M = R*(1-N^2)/2 by linarith]
  field_simp
  ring

theorem peak (N : ℝ) (hn : 0 ≤ N) :
    3*sqrt 3*N*(1-N^2) ≤ 2 := by
  have s := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have e : 2-3*sqrt 3*N*(1-N^2)=(sqrt 3*N-1)^2*(sqrt 3*N+2) := by
    linear_combination -sqrt 3*N^3*s
  exact sub_nonneg.mp (e.symm ▸ (show 0 ≤ (sqrt 3*N-1)^2*(sqrt 3*N+2) by positivity))

theorem crossing (N M R Δ W h A : ℝ) (hn : 0 < N) (hN : N ≤ 1)
    (hd : 0 < Δ) (hm : 2*M = R*(1-N^2)) (hw : W ≤ M)
    (hc : R ≤ N*Δ) (ha : A*h ≤ Δ*W) :
    3*sqrt 3*A*h ≤ Δ^2 := by
  have e := mul_le_mul_of_nonneg_right hc (show 0 ≤ 1-N^2 by nlinarith)
  have b : A*h ≤ Δ*(N*Δ*(1-N^2)/2) := by
    exact ha.trans (mul_le_mul_of_nonneg_left (by linarith) hd.le)
  have t := mul_le_mul_of_nonneg_left b (show 0 ≤ 3*sqrt 3 by positivity)
  linarith [mul_le_mul_of_nonneg_right (peak N hn.le) (sq_nonneg Δ)]

theorem feasible (R N M : ℝ) (s : 3*N^2 = 1)
    (m : 2*M = R*(1-N^2)) : 3*M = R := by
  linear_combination 3/2*m - R/2*s

theorem averageCap {ι : Type} [Fintype ι] (p : ι → ℝ) (K : ι → ι → ℝ)
    (a : ℝ) (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (cap : ∀ i j, a*K i j ≤ 1) :
    a*(∑ i, p i * ∑ j, p j * K i j) ≤ 1 := by
  have row (i : ι) : a*(∑ j, p j*K i j) ≤ 1 := by
    rw [mul_sum]
    apply le_trans _ mass.le
    apply sum_le_sum
    intro j _
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (hp j) (cap i j)
  rw [mul_sum]
  apply le_trans _ mass.le
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (hp i) (row i)

theorem sufficient (h Δ : ℝ) (hd : 0 < Δ)
    (b : 6*sqrt 3*π*h < Δ^2) :
    2*π*h/Δ < (Δ/sqrt 3)/3 := by
  rw [div_lt_iff₀ hd]
  field_simp
  linarith

theorem phaseCap (A x K : ℝ) (hx : |x| ≤ A) (ha : A < π)
    (hk : 0 ≤ K) (geo : cos (x/2)^2*K ≤ 1) :
    cos (A/2)^2*K ≤ 1 := by
  have h0 := (abs_nonneg x).trans hx
  have pos : 0 < cos (A/2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have cmp : cos (A/2) ≤ cos (x/2) := by
    rw [← cos_abs (x/2), abs_div, abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le cmp 2) hk).trans geo

theorem schedule (N M R Δ W h q : ℝ) (hn : 0 < N) (hN : N ≤ 1)
    (hd : 0 < Δ) (hm : 2*M = R*(1-N^2)) (hw : W ≤ M)
    (hc : R ≤ N*Δ) (hh : 0 < h) (hq : 0 < q) (ww : 0 ≤ W)
    (test : ∀ n : ℕ, 0 < n → Δ*W/h < π →
      (n:ℝ)*(q/(2*(1+q)))*cos (Δ*W/h/2)^2 ≤ 1) :
    3*sqrt 3*π*h ≤ Δ^2 := by
  exact crossing N M R Δ W h π hn hN hd hm hw hc
    ((le_div_iff₀ hh).mp (allTicks _ q hq (by positivity) test))

end ActionAperture
