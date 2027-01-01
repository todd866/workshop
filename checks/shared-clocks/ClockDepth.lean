import Mathlib

/-! Algebra, order comparison and feedback bounds for CLOCK_DEPTH.md.
The characteristic field equations and smooth expansions are analytic inputs. -/
namespace ClockDepth
noncomputable section
open Finset Filter Topology

/-- One more pair of null integrations. -/
def coeff (p i : ℕ) : ℝ :=
  (p.factorial : ℝ) / (i.factorial * ((p+i).factorial : ℝ))

def conv (p q n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), coeff p i * coeff q (n-i)

theorem lift_coeff (p i : ℕ) :
    ((i:ℝ)+1)*(p+i+1:ℝ)*coeff p (i+1) = coeff p i := by
  unfold coeff
  rw [← Nat.add_assoc, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have h : (0:ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  have k : (0:ℝ) < (p+i).factorial := by exact_mod_cast Nat.factorial_pos (p+i)
  field_simp

theorem coeff_pos (p i : ℕ) : 0 < coeff p i := by
  unfold coeff
  have h : (0:ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  have k : (0:ℝ) < (p+i).factorial := by exact_mod_cast Nat.factorial_pos (p+i)
  have h' : (0:ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  positivity

theorem conv_pos (p q d : ℕ) : 0 < conv p q d := by
  exact Finset.sum_pos (fun i _ => mul_pos (coeff_pos _ _) (coeff_pos _ _))
    (Finset.nonempty_range_iff.mpr (by omega))

theorem conv_symm (p q n : ℕ) : conv p q n = conv q p n := by
  unfold conv
  rw [← sum_range_reflect (fun i => coeff q i * coeff p (n-i))]
  apply Finset.sum_congr rfl
  intro i hi
  have he : n-(n+1-1-i) = i := by have := mem_range.mp hi; omega
  rw [he, mul_comm]
  rfl

theorem vandermonde (p q n : ℕ) :
    conv p q n = (p.factorial:ℝ)*q.factorial /
      ((p+n).factorial * ((q+n).factorial:ℝ)) *
      ((q+n+(p+n)).choose n:ℝ) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (q+n).choose i * (p+n).choose j)]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [Nat.cast_choose ℝ (show i ≤ q+n by omega),
    Nat.cast_choose ℝ (show n-i ≤ p+n by omega),
    show q+n-i=q+(n-i) by omega, show p+n-(n-i)=p+i by omega]
  have h (k : ℕ) : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h1 := h (p+n)
  have h2 := h (q+n)
  unfold coeff
  field_simp

/-- Leading coefficient before the two final integrations for the boost. -/
def energy (p q n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1),
    (((p:ℝ)+i)*(q+((n-i:ℕ):ℝ)) + (i:ℝ)*((n-i:ℕ):ℝ)) *
    (coeff p i * coeff q (n-i))

theorem shift_left (p q n : ℕ) :
    ∑ i ∈ range (n+1+1), (i:ℝ)*(p+i:ℝ)*(coeff p i*coeff q (n+1-i)) =
      conv p q n := by
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, Nat.cast_succ, ← add_assoc, lift_coeff, Nat.add_sub_add_right]

theorem shift_right (p q n : ℕ) :
    ∑ i ∈ range (n+1+1), ((n+1-i:ℕ):ℝ)*(q+((n+1-i:ℕ):ℝ))*
      (coeff p i*coeff q (n+1-i)) = conv p q n := by
  rw [conv_symm, ← shift_left, ← sum_range_reflect
    (fun i => (i:ℝ)*(q+i:ℝ)*(coeff q i*coeff p (n+1-i)))]
  apply Finset.sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show n+1+1-1=n+1 by omega, show n+1-(n+1-i)=i by omega, mul_comm (coeff p i)]

theorem energy_conv (p q n : ℕ) :
    energy p q (n+1) = ((p:ℝ)+n+1)*(q+n+1:ℝ)*conv p q (n+1) - 2*conv p q n := by
  have h := congrArg₂ (· + ·) (shift_left p q n) (shift_right p q n)
  rw [← two_mul] at h
  rw [← h, ← sum_add_distrib]
  unfold energy conv
  rw [Finset.mul_sum, ← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n+1 := by have := mem_range.mp hi; omega
  rw [Nat.cast_sub hi', Nat.cast_succ]
  ring

theorem mixed_moment {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : H →ₗ[ℝ] H} (hs : M.IsSymmetric) (e f : H) (i j : ℕ) :
    inner ℝ ((M^i) e) ((M^j) f) = inner ℝ e ((M^(i+j)) f) := by
  rw [pow_add, (hs.pow i) e ((M^j) f)]
  rfl

theorem conv_closed (p q n : ℕ) :
    conv p q n = ((p.factorial:ℝ)*q.factorial * (p+q+2*n).factorial) /
      ((p+n).factorial * ((q+n).factorial:ℝ) * n.factorial * (p+q+n).factorial) := by
  rw [vandermonde, show q+n+(p+n)=p+q+2*n by omega,
    Nat.cast_choose ℝ (by omega : n ≤ p+q+2*n), show p+q+2*n-n=p+q+n by omega]
  ring

theorem conv_step (p q n : ℕ) :
    conv p q (n+1) = conv p q n *
      (((p:ℝ)+q+2*n+2)*(p+q+2*n+1:ℝ)) /
      ((((p:ℝ)+n+1)*(q+n+1:ℝ))*(((n:ℝ)+1)*(p+q+n+1:ℝ))) := by
  rw [conv_closed, conv_closed, show p+q+2*(n+1)=p+q+2*n+1+1 by omega,
    show p+(n+1) = p+n+1 by omega, show q+(n+1)=q+n+1 by omega,
    show p+q+(n+1)=p+q+n+1 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one]
  field_simp
  ring

/-- Factor that can be obtained from the ratio of two geometric readings. -/
def ratio (p q d : ℝ) :=
  2*((1+(q-1)/(p+d))/(p+q+d))/(q+d) +
  ((p+q)*(p+q-1))/(d*(p+q+d)*(p+d)*(q+d))

theorem ratio_formula {p q d : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 < d) :
    ratio p q d =
    (((p+q+2*d)*(p+q+2*d-1))/(d*(p+q+d))-2)/((p+d)*(q+d)) := by
  unfold ratio
  field_simp
  ring

theorem energy_ratio (p q n : ℕ) :
    energy p q (n+1) / (((p:ℝ)+n+1)*(q+n+1:ℝ)) =
      conv p q n * ratio p q (n+1:ℝ) := by
  rw [energy_conv, conv_step, ratio_formula (by positivity) (by positivity) (by positivity)]
  have h1 : (p:ℝ)+q+2*(n+1:ℝ) = p+q+2*n+2 := by ring
  rw [h1, show (p:ℝ)+q+2*n+2-1=p+q+2*n+1 by ring,
    ← add_assoc (p:ℝ) n 1, ← add_assoc (q:ℝ) n 1, ← add_assoc ((p:ℝ)+q) n 1]
  field_simp

theorem ratio_pos {p q d : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : 0 < d) :
    0 < ratio p q d := by
  have hp' : 0 < p := by linarith
  have hq' : 0 < q := by linarith
  have h1 : 0 ≤ q-1 := by linarith
  have h2 : 0 < p+q-1 := by linarith
  unfold ratio
  positivity

theorem ratio_strict {p q x y : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hx : 0 < x) (hxy : x < y) : ratio p q y < ratio p q x := by
  have hp' : 0 < p := by linarith
  have hq' : 0 < q := by linarith
  have hy : 0 < y := by linarith
  have h1 : 0 ≤ q-1 := by linarith
  have h2 : 0 < p+q-1 := by linarith
  have step : ∀ a b c d : ℝ, 0 ≤ a → a ≤ b → 0 < c → c ≤ d → a/d ≤ b/c := by
    intro a b c d ha hab hc hcd
    exact (div_le_div_of_nonneg_left ha hc hcd).trans (div_le_div_of_nonneg_right hab hc.le)
  unfold ratio
  apply add_lt_add_of_le_of_lt
  · apply step _ _ _ _ (by positivity) _ (by positivity) (by linarith)
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    apply step _ _ _ _ (by positivity) _ (by positivity) (by linarith)
    exact add_le_add le_rfl (div_le_div_of_nonneg_left h1 (by positivity) (by linarith))
  · exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (by gcongr)

theorem unique_order {p q x y : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hx : 0 < x) (hy : 0 < y) (he : ratio p q x = ratio p q y) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim (ne_of_lt (ratio_strict hp hq hx h) he.symm)
  · exact h
  · exact False.elim (ne_of_lt (ratio_strict hp hq hy h) he)

theorem calibration : ratio 2 3 1 = 5/12 ∧ ratio 2 3 2 = 11/70 ∧
    ratio 2 3 3 = 31/360 := by norm_num [ratio]

/-- Uniform norm absorption for the forced difference of two characteristic
solutions with the same null data. -/
theorem feedback {D R l : ℝ} (hd : 0 ≤ D) (hl : 0 ≤ l) (hu : l ≤ 1/2)
    (h : D ≤ R + l*D) : D ≤ 2*R ∧ l*D ≤ 2*l*R := by
  have hb : D ≤ 2*R := by linarith [mul_le_mul_of_nonneg_right hu hd]
  exact ⟨hb, by linarith [mul_le_mul_of_nonneg_left hb hl]⟩

theorem feedback_limit {d l : ℕ → ℝ} {C : ℝ} (hl : Tendsto l atTop (𝓝 0))
    (hp : ∀ n, 0 ≤ l n) (hd : ∀ n, 0 ≤ d n)
    (he : ∀ n, d n ≤ C + l n*d n) :
    Tendsto (fun n => l n*d n) atTop (𝓝 0) := by
  have ha : ∀ᶠ n in atTop, l n*d n ≤ 2*l n*C := by
    filter_upwards [hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
    exact (feedback (hd n) (hp n) (le_of_lt hn) (he n)).2
  exact squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (hp n) (hd n)) ha
    (by simpa using (hl.const_mul 2).mul_const C)

theorem two_readings {A B : ℕ → ℝ} {c d : ℝ}
    (ha : Tendsto A atTop (𝓝 c)) (hb : Tendsto B atTop (𝓝 (c*d))) (hc : c ≠ 0) :
    Tendsto (fun n => B n/A n) atTop (𝓝 d) := by
  have he := hb.div ha hc
  rw [mul_div_cancel_left₀ _ hc] at he
  exact he

section State
variable {H : Type*} [AddCommGroup H] [Module ℝ H]
variable (M : Module.End ℝ H) (f : H) (e : H →ₗ[ℝ] ℝ)

/-- A delay in the first nonzero mixed moment forces an independent
chain of internal states. This uses no eigenvalue or graph assumptions. -/
theorem independent_orbit {d : ℕ}
    (hz : ∀ j < d, e ((M^j) f) = 0) (hd : e ((M^d) f) ≠ 0) :
    LinearIndependent ℝ (fun i : Fin (d+1) => (M^i.val) f) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro w hw i
  by_contra hi
  let S := Finset.univ.filter (fun j => w j ≠ 0)
  have hmem (j) : j ∈ S ↔ w j ≠ 0 := by simp [S]
  have hne : S.Nonempty := ⟨i, (hmem i).mpr hi⟩
  let k := S.max' hne
  have hk : w k ≠ 0 := (hmem k).mp (S.max'_mem hne)
  let g : H →ₗ[ℝ] ℝ := e.comp (M^(d-k.val))
  have eval (j : Fin (d+1)) : g ((M^j.val) f) = e ((M^(d-k.val+j.val)) f) := by
    rw [pow_add]
    rfl
  have h := congrArg g hw
  rw [map_sum, map_zero] at h
  simp only [map_smul, eval, smul_eq_mul] at h
  rw [Finset.sum_eq_single_of_mem k (mem_univ _) ?_] at h
  · rw [Nat.sub_add_cancel (by omega : k.val ≤ d)] at h
    exact (mul_ne_zero hk hd) h
  · intro j _ hj
    by_cases h0 : w j = 0
    · simp [h0]
    · have hle : j ≤ k := S.le_max' j ((hmem j).mpr h0)
      rw [hz _ (by omega), mul_zero]

variable [Module.Finite ℝ H]

theorem dimension_bound {d : ℕ}
    (hz : ∀ j < d, e ((M^j) f) = 0) (hd : e ((M^d) f) ≠ 0) :
    d+1 ≤ Module.finrank ℝ H := by
  simpa using (independent_orbit M f e hz hd).fintype_card_le_finrank

theorem finite_silence
    (hz : ∀ j < Module.finrank ℝ H, e ((M^j) f) = 0) :
    ∀ j : ℕ, e ((M^j) f) = 0 := by
  classical
  by_contra! h
  have hx := Nat.find_spec h
  have hc : ∀ j < Nat.find h, e ((M^j) f) = 0 := by
    intro j hj
    exact not_ne_iff.mp (Nat.find_min h hj)
  have hm := dimension_bound M f e hc hx
  exact hx (hz _ hm)

/-- Compose the analytic asymptotic inputs with the dimension certificate.
The two sequences have already been divided by their shared monomial scale. -/
theorem dimension_from_readings {p q : ℝ} {d observed : ℕ} {A B : ℕ → ℝ} {c : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : 0 < d) (ho : 0 < observed)
    (hz : ∀ j < d, e ((M^j) f) = 0) (hm : e ((M^d) f) ≠ 0)
    (ha : Tendsto A atTop (𝓝 c)) (hc : c ≠ 0)
    (hb : Tendsto B atTop (𝓝 (c*ratio p q d)))
    (hr : Tendsto (fun n => B n / A n) atTop (𝓝 (ratio p q observed))) :
    observed+1 ≤ Module.finrank ℝ H := by
  have h := tendsto_nhds_unique hr (two_readings ha hb hc)
  have hu := unique_order hp hq (by exact_mod_cast ho) (by exact_mod_cast hd) h
  have he : observed = d := by exact_mod_cast hu
  rw [he]
  exact dimension_bound M f e hz hm

end State

/-- A fixed two-mode covariance calibration is needed to turn a recovered
moment into a statement about the selected quantum modes. -/
theorem calibrated_epr (z : ℝ) :
    (5/4)*(2-2*(3/5))+(4/5)*(2+2*z) < 2 ↔ z < -3/8 := by
  constructor <;> intro h <;> linarith

theorem separable_alternative {z : ℝ} (hz : -3/5 ≤ z) :
    1/4 ≤ 1*(1+z) := by linarith

/-- Taking the corner curvature instead of the angular projection removes
the convolution coefficient altogether. -/
def meanRatio (p q d : ℝ) := 1 / ((p+d)*(q+d))

theorem mean_strict {p q x y : ℝ} (hp : 0 < p) (hq : 0 < q) (hx : 0 < x)
    (hy : x < y) : meanRatio p q y < meanRatio p q x := by
  unfold meanRatio
  have h : 0 < y := lt_trans hx hy
  exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)

theorem loop_control {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) :
    meanRatio p q x - meanRatio p q (x+1) =
      (p+q+2*x+1)/((p+x)*(q+x)*((p+(x+1))*(q+(x+1)))) := by
  unfold meanRatio
  field_simp
  ring

theorem resolution {r s ε x : ℝ} (hx : |x-r| ≤ ε) (he : 2*ε < r-s) :
    ε < |x-s| := by
  have h := abs_le.mp hx
  exact lt_of_lt_of_le (by linarith : ε < x-s) (le_abs_self _)

theorem mean_values : meanRatio 2 3 1 = 1/12 ∧ meanRatio 2 3 2 = 1/20 ∧
    meanRatio 2 3 3 = 1/30 ∧ meanRatio 2 3 6 = 1/72 := by norm_num [meanRatio]

theorem dimension_from_loop {H : Type*} [AddCommGroup H] [Module ℝ H] [Module.Finite ℝ H]
    (M : Module.End ℝ H) (f : H) (e : H →ₗ[ℝ] ℝ)
    {p q : ℝ} {d observed : ℕ} {A B : ℕ → ℝ} {c : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) (ho : 0 < observed)
    (hz : ∀ j < d, e ((M^j) f) = 0) (hm : e ((M^d) f) ≠ 0)
    (ha : Tendsto A atTop (𝓝 c)) (hc : c ≠ 0)
    (hb : Tendsto B atTop (𝓝 (c*meanRatio p q d)))
    (hr : Tendsto (fun n => B n/A n) atTop (𝓝 (meanRatio p q observed))) :
    observed+1 ≤ Module.finrank ℝ H := by
  have h := tendsto_nhds_unique hr (two_readings ha hb hc)
  rcases lt_trichotomy observed d with hlt|heq|hgt
  · have h1 := mean_strict hp hq (Nat.cast_pos.mpr ho) (Nat.cast_lt.mpr hlt)
    exact False.elim (ne_of_lt h1 h.symm)
  · rw [heq]
    exact dimension_bound M f e hz hm
  · have h1 := mean_strict hp hq (Nat.cast_pos.mpr hd) (Nat.cast_lt.mpr hgt)
    exact False.elim (ne_of_lt h1 h)

section Prerequisites
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem reversed_product (A B C D : H) :
    inner ℝ (A+B) (C+D) - inner ℝ (A-B) (C-D) =
      2*(inner ℝ A D + inner ℝ B C) := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  ring

theorem lower_terms_vanish {M : Module.End ℝ H} (hs : M.IsSymmetric)
    (e f : H) {d : ℕ} (hd : 0 < d) (hz : ∀ n < d, inner ℝ e ((M^n) f) = 0) :
    inner ℝ e f = 0 ∧
    ∀ i j : ℕ, i+j < d → inner ℝ ((M^i) e) ((M^j) f) = 0 := by
  constructor
  · simpa using hz 0 hd
  · intro i j hij
    exact (mixed_moment hs e f i j).trans (hz _ hij)

theorem lower_potential_terms {M : Module.End ℝ H} (hs : M.IsSymmetric)
    (e f : H) {d : ℕ} (hz : ∀ n < d, inner ℝ e ((M^n) f) = 0)
    (i j : ℕ) (hij : i+j+1 < d) :
    inner ℝ ((M^i) e) (M ((M^j) f)) = 0 := by
  have h : M ((M^j) f) = (M^(j+1)) f := by rw [pow_succ']; rfl
  rw [h, mixed_moment hs]
  exact hz _ (by omega)

end Prerequisites

end
end ClockDepth
#print axioms ClockDepth.lift_coeff
#print axioms ClockDepth.coeff_pos
#print axioms ClockDepth.conv_pos
#print axioms ClockDepth.conv_symm
#print axioms ClockDepth.vandermonde
#print axioms ClockDepth.shift_left
#print axioms ClockDepth.shift_right
#print axioms ClockDepth.energy_conv
#print axioms ClockDepth.mixed_moment
#print axioms ClockDepth.conv_closed
#print axioms ClockDepth.conv_step
#print axioms ClockDepth.ratio_formula
#print axioms ClockDepth.energy_ratio
#print axioms ClockDepth.ratio_pos
#print axioms ClockDepth.ratio_strict
#print axioms ClockDepth.unique_order
#print axioms ClockDepth.calibration
#print axioms ClockDepth.feedback
#print axioms ClockDepth.feedback_limit
#print axioms ClockDepth.two_readings
#print axioms ClockDepth.independent_orbit
#print axioms ClockDepth.dimension_bound
#print axioms ClockDepth.finite_silence
#print axioms ClockDepth.dimension_from_readings
#print axioms ClockDepth.calibrated_epr
#print axioms ClockDepth.separable_alternative
#print axioms ClockDepth.mean_strict
#print axioms ClockDepth.loop_control
#print axioms ClockDepth.resolution
#print axioms ClockDepth.mean_values
#print axioms ClockDepth.dimension_from_loop
#print axioms ClockDepth.reversed_product
#print axioms ClockDepth.lower_terms_vanish
#print axioms ClockDepth.lower_potential_terms
