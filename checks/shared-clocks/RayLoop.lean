import Mathlib

/- The input weights below are those of the nonmandatory harmonics.
   Their identification and positivity for the random routes, and the
   reduction of physical readout to the spectral sum, are written separately. -/
namespace RayLoop
open Filter Topology Finset

noncomputable section

def amp (z : ℂ) (n : ℕ) : ℝ := ‖∑ j ∈ range n, z^j‖ / n

theorem atOne (n : ℕ) (hn : 0 < n) : amp 1 n = 1 := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  simp [amp,h.ne']

theorem uniformBound {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) : amp z n ≤ 1 := by
  by_cases hn : n = 0
  · simp [amp,hn]
  have h : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [amp, div_le_iff₀ h, one_mul]
  exact (norm_sum_le _ _).trans (by simp [norm_pow,hz])

theorem decay {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    Tendsto (amp z) atTop (𝓝 0) := by
  have hp : 0 < ‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlim := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2/‖z-1‖)
  rw [mul_zero] at hlim
  refine squeeze_zero (fun n => by unfold amp; positivity) (fun n => ?_) hlim
  have h : ‖∑ j ∈ range n, z^j‖ ≤ 2/‖z-1‖ := by
    rw [le_div_iff₀ hp, ← norm_mul, geom_sum_mul]
    exact (norm_sub_le _ _).trans (by simp [norm_pow,hz]; norm_num)
  rw [amp, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right h (by positivity)

variable {ι : Type*} (w : ι → ℝ) (z : ι → ℂ)

def gap (n : ℕ) : ℝ := ∑' i, w i * (amp (z i) n)^2

open scoped Classical in
def residual : ℝ := ∑' i, if z i = 1 then w i else 0

theorem limit (hw : Summable w) (hp : ∀ i, 0 < w i) (hz : ∀ i, ‖z i‖ = 1) :
    Tendsto (gap w z) atTop (𝓝 (residual w z)) := by
  classical
  unfold gap residual
  apply tendsto_tsum_of_dominated_convergence (f := fun n i => w i * (amp (z i) n)^2)
    (g := fun i => if z i = 1 then w i else 0) hw
  · intro i
    by_cases e : z i = 1
    · simp only [e, ite_true]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      simp [atOne n hn]
    · simpa [e] using ((decay (hz i) e).pow 2).const_mul (w i)
  · apply Eventually.of_forall
    intro n i
    have hn : 0 ≤ amp (z i) n := by unfold amp; positivity
    have ht := hp i
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ w i * (amp (z i) n)^2)]
    exact mul_le_of_le_one_right ht.le (by nlinarith [uniformBound (hz i) n])

theorem zeroIff (hw : Summable w) (hp : ∀ i, 0 < w i) :
    residual w z = 0 ↔ ∀ i, z i ≠ 1 := by
  classical
  unfold residual
  constructor
  · intro h i e
    have nn (j : ι) : 0 ≤ if z j = 1 then w j else 0 := by
      split
      · exact (hp j).le
      · exact le_rfl
    have hs : Summable (fun j => if z j = 1 then w j else 0) :=
      Summable.of_nonneg_of_le nn (fun j => by split <;> first | exact le_rfl | exact (hp j).le) hw
    have b := hs.le_tsum i (fun j _ => nn j)
    simp only [e, ite_true, h] at b
    exact (hp i).not_ge b
  · intro h
    simp [h]

theorem optimal (hw : Summable w) (hp : ∀ i, 0 < w i) (hz : ∀ i, ‖z i‖ = 1) :
    Tendsto (gap w z) atTop (𝓝 0) ↔ ∀ i, z i ≠ 1 := by
  have h := limit w z hw hp hz
  rw [← zeroIff w z hw hp]
  exact ⟨fun e => tendsto_nhds_unique h e, fun e => e ▸ h⟩

theorem guaranteed {n : ℕ} (hn : 0 < n) (hw : Summable w) (hp : ∀ i, 0 < w i)
    (hz : ∀ i, ‖z i‖ = 1) {i : ι} (he : z i = 1) : w i ≤ gap w z n := by
  have nonneg (j : ι) := mul_nonneg (hp j).le (sq_nonneg (amp (z j) n))
  have hs : Summable (fun j => w j * (amp (z j) n)^2) := by
    apply Summable.of_nonneg_of_le nonneg _ hw
    intro j
    have ha : 0 ≤ amp (z j) n := by unfold amp; positivity
    exact mul_le_of_le_one_right (hp j).le (by nlinarith [uniformBound (hz j) n])
  have ht := hs.le_tsum i (fun j _ => nonneg j)
  simpa [he,atOne n hn,gap] using ht

theorem rounded {v : ℝ} (hv : 1 ≤ v ∧ v ≤ 2) (b : ℕ) (hb : 0 < b) :
    let x := (⌊(b:ℝ)*v⌋ : ℝ)/b
    1 ≤ x ∧ x ≤ 2 ∧ |x-v| ≤ 1/(b:ℝ) := by
  have pos : (0:ℝ) < b := by exact_mod_cast hb
  have ub := Int.floor_le ((b:ℝ)*v)
  have lb := Int.lt_floor_add_one ((b:ℝ)*v)
  have lo : (b:ℤ) ≤ ⌊(b:ℝ)*v⌋ := by
    rw [Int.le_floor]
    push_cast
    nlinarith
  have lt : (b:ℝ) ≤ (⌊(b:ℝ)*v⌋ : ℝ) := by exact_mod_cast lo
  dsimp
  refine ⟨(le_div_iff₀ pos).mpr (by linarith), (div_le_iff₀ pos).mpr (by nlinarith), ?_⟩
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem windowLoss {n : ℝ} (hn : 0 < n) {mass : ℝ} (hm : mass ≤ 1/4) :
    mass*(7/n)/2 ≤ 7/(8*n) := by
  field_simp
  linarith

theorem pivot {c d a : ℝ} (ha : 1 ≤ |a|) (h : c-d = a) :
    1/2 ≤ |c| ∨ 1/2 ≤ |d| := by
  rw [← h] at ha
  by_contra! e
  linarith [abs_sub c d]

theorem density {x d : ℝ} (hx : x ≤ 5/2) (hd : 1/2 ≤ d) :
    (40/39)*(1+x/d) < 7 := by
  have h : x/d ≤ 5 := (div_le_iff₀ (by linarith : 0 < d)).mpr (by linarith)
  linarith

theorem oldRates :
    (760:ℝ)/(16*40*39^2*256) - 7/(8*4194304) > 1/1000000 := by norm_num

theorem pilotRatio {x y a b e : ℝ} (hx : 1/2 ≤ x) (hb : 1/2 ≤ b)
    (ha : |a| ≤ 5/2) (he : 0 ≤ e) (h₁ : |y-a| ≤ 2*e) (h₂ : |b-x| ≤ 2*e) :
    |y/x-a/b| ≤ 24*e := by
  have h : |(y-a)/x| ≤ 4*e := by
    rw [abs_div, abs_of_pos (by linarith : 0 < x), div_le_iff₀ (by linarith : 0 < x)]
    nlinarith
  have j : |a*(b-x)/(x*b)| ≤ 20*e := by
    have hp : 1/4 ≤ x*b := by nlinarith
    rw [abs_div,abs_of_pos (by linarith : 0 < x*b),abs_mul,div_le_iff₀ (by linarith : 0 < x*b)]
    nlinarith [mul_le_mul ha h₂ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 5/2)]
  rw [show y/x-a/b = (y-a)/x+a*(b-x)/(x*b) by
        have hx' : 0 < x := by linarith
        have hb' : 0 < b := by linarith
        field_simp
        ring]
  exact (abs_add_le _ _).trans (by linarith)

theorem Aedge {l : ℝ} (hl : 1/4 ≤ l ∧ l ≤ 27/100) :
    l*(9/64)*(9/50) - 1/200 - 1/2048 > 1/1300 := by linarith

theorem Bedge {l : ℝ} (hl : 1/4 ≤ l ∧ l ≤ 27/100) :
    (1-l)*(7/8)*(17/256)-l*(17/128)-1/200-1/2048 > 1/1300 := by linarith

end
end RayLoop
