import Mathlib

/- Continuous power at shared and private rotor ports.
The mechanical hypotheses are given in CLOCK_RAY_DRIVE.md. -/
namespace RayDrive
noncomputable section
open Finset

def force (d v : ℝ) := 2 + d/2 - (2+d)*v
def power (d v : ℝ) := (1+d)*v^2
def loss (d v : ℝ) := (3+d)*(v-1)^2

theorem split (d v : ℝ) :
    power d v + loss d v + (2*v-1)*force d v = 1+d/2 := by
  unfold power loss force
  ring

/-- Plug in rates of change of energy and angular momentum.
J is the rate of discarded work inside the coupling. -/
theorem network {ι : Type} [Fintype ι] (d v : ι → ℝ) (E M J : ℝ)
    (hd : ∑ i, d i = 0)
    (he : E + J = ∑ i, v i * force (d i) (v i))
    (hm : M = ∑ i, force (d i) (v i)) :
    (∑ i, power (d i) (v i)) + (∑ i, loss (d i) (v i)) + 2*J + (2*E - M)
      = Fintype.card ι := by
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl
    (fun i _ => split (d i) (v i))
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one, ← sum_div, hd, zero_div, add_zero] at h
  have aux : (∑ i, (2*v i-1)*force (d i) (v i)) = 2*(E+J)-M := by
    rw [he, hm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intros
    ring
  linarith

theorem controls_speed (d v : ℝ) (hd : -1 ≤ d) :
    2*(v-1)^2 ≤ loss d v := by
  unfold loss
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem cut_factor (d : ℝ) (hl : -1 ≤ d) (hu : d ≤ 1) :
    (2+d)^2 ≤ (9/4)*(3+d) := by
  nlinarith [mul_nonneg (show 0 ≤ 1-d by linarith) (show 0 ≤ 11+4*d by linarith)]

theorem cut_point (d v : ℝ) (hl : -1 ≤ d) (hu : d ≤ 1) :
    (force d v + d/2)^2 ≤ (9/4)*loss d v := by
  rw [show force d v + d/2 = -(2+d)*(v-1) by unfold force; ring, mul_pow, neg_sq]
  unfold loss
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cut_factor d hl hu) (sq_nonneg _)

theorem cut_sum {ι : Type} [Fintype ι] (d v : ι → ℝ)
    (hl : ∀ i, -1 ≤ d i) (hu : ∀ i, d i ≤ 1) :
    (∑ i, (force (d i) (v i) + d i/2))^2 ≤
      (Fintype.card ι : ℝ)*((9/4)*∑ i, loss (d i) (v i)) := by
  let f := fun i => force (d i) (v i) + d i/2
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ => (1:ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, card_univ, mul_one] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => cut_point _ _ (hl i) (hu i)

def rate (d : ℝ) := (2+d/2)/(2+d)

theorem steady (d : ℝ) (h : -1 ≤ d) : force d (rate d) = 0 := by
  have hp : 0 < 2+d := by linarith
  unfold force rate
  field_simp
  ring

theorem rate_gap (d : ℝ) (hl : -1 ≤ d) (hu : d ≤ 1) :
    d^2/9 ≤ loss d (rate d) := by
  have h := cut_point d (rate d) hl hu
  rw [steady d hl] at h
  linarith

theorem unmatched (p n m l : ℕ) (cop : Nat.Coprime n p)
    (hm : 0 < m) (hs : m < n) : p*m ≠ n*l := by
  intro h
  have hd : n ∣ m := cop.dvd_of_dvd_mul_left ⟨l,h⟩
  exact (not_le.mpr hs) (Nat.le_of_dvd hm hd)

theorem separated (p n m l : ℕ) (cop : Nat.Coprime n p)
    (hm : 0 < m) (hs : m < n) :
    1 ≤ ((p:ℝ)*m - n*l)^2 := by
  have h := unmatched p n m l cop hm hs
  rcases h.lt_or_gt with h' | h'
  · have h₁ : (p:ℝ)*m + 1 ≤ n*l := by exact_mod_cast h'
    nlinarith
  · have h₁ : (n:ℝ)*l + 1 ≤ p*m := by exact_mod_cast h'
    nlinarith

theorem component_cost (m n d : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hd : -1 ≤ d) (hu : d ≤ 1) (h : 1 ≤ (n*m*d)^2) :
    1/(9*n^2*m) ≤ m*loss d (rate d) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (rate_gap d hd hu) hm.le)
  field_simp
  nlinarith

/-- Cauchy on a partition with r parts has given B*n ≥ r^2.
B is the sum of the reciprocal component sizes. -/
theorem link_price (n r B c : ℝ) (hn : 0 < n) (hr : 1 < r)
    (hb : r^2 ≤ B*n) (hc : c < 4/(9*n^3)) :
    (r-1)*c < B/(9*n^2) := by
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hc (by linarith : 0 < r-1))
  field_simp
  nlinarith [sq_nonneg (r-2)]

theorem private_response (d a w c s : ℝ) (hd : -1 ≤ d) :
    let h := 2+d
    let k := 2*a/(h^2+w^2)
    k*(-h*w*s+w^2*c) + h*(k*(h*c+w*s)) = 2*a*c := by
  dsimp
  have hp : 0 < (2+d)^2+w^2 := by nlinarith [sq_nonneg w]
  field_simp
  ring

theorem private_average (d a w : ℝ) (hd : -1 ≤ d) :
    let h := 2+d
    let k := 2*a/(h^2+w^2)
    (1+d)*k^2*(h^2+w^2)/2 = 2*(1+d)*a^2/(h^2+w^2) := by
  dsimp
  have hp : 0 < (2+d)^2+w^2 := by nlinarith [sq_nonneg w]
  field_simp

theorem loss_formula (d : ℝ) (hd : -1 ≤ d) :
    loss d (rate d) = (3+d)*d^2/(4*(2+d)^2) := by
  have hp : 0 < 2+d := by linarith
  unfold loss rate
  field_simp
  ring

theorem upper_gap (d : ℝ) (hd : -1 ≤ d) :
    loss d (rate d) ≤ d^2/2 := by
  rw [loss_formula d hd]
  have hp : 0 < 2+d := by linarith
  have h : 3+d ≤ 2*(2+d)^2 := by nlinarith [sq_nonneg (1+d)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg d)]

theorem two_sizes (n m k : ℝ) (hm : 0 < m) (hk : 0 < k)
    (hs : m + k = n) (hd : k - m = 1) :
    (1/m + 1/k)/(2*n^2) = 2/(n*(n^2-1)) := by
  have h : n^2-1 = 4*m*k := by
    rw [← hs]
    have h₁ : k = m+1 := by linarith
    rw [h₁]
    ring
  have hn : 0 < n := by linarith
  rw [h]
  field_simp
  nlinarith

theorem empty_block (r n : ℝ) (hr : 3 ≤ r) (hn : 11 ≤ n) :
    (r-1)*(2/(n*(n^2-1))) < (r-2)*(4/(9*n^2)) := by
  have hp : 0 < n := by linarith
  have hh : 0 < n^2-1 := by nlinarith
  have h : 2/(n*(n^2-1)) < 2/(9*n^2) := by
    field_simp
    nlinarith
  calc
    _ < (r-1)*(2/(9*n^2)) := mul_lt_mul_of_pos_left h (by linarith)
    _ ≤ _ := by field_simp; linarith

theorem private_use (d a w : ℝ) (hd : -1 < d) (ha : 0 < a) :
    0 < 2*(1+d)*a^2/((2+d)^2+w^2) := by
  have h : 0 < 1+d := by linarith
  have h' : 0 < 2+d := by linarith
  positivity

theorem finite_budget (n T P D J E₀ E₁ M₀ M₁ : ℝ)
    (h : P + D + 2*J + (2*E₁-M₁) - (2*E₀-M₀) = n*T)
    (hj : 0 ≤ J) (he : -n/4 ≤ 2*E₁-M₁) :
    P + D ≤ n*T + (2*E₀-M₀) + n/4 := by linarith

theorem boundary (v : ℝ) : -1/4 ≤ 2*(v^2/2)-v := by
  nlinarith [sq_nonneg (v-1/2)]

theorem duty (F D τ e L : ℝ)
    (hd : |D/2+e| ≤ F*τ) (he : |e| ≤ L) : |D|/2 ≤ F*τ+L := by
  rw [abs_le] at hd he
  rcases le_total 0 D with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_nonpos h]
    linarith

/-- The convex part of the loss has a uniform tangent remainder. -/
theorem tangent (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (ux : x ≤ 3) (uy : y ≤ 3) :
    (x-y)^2/27 ≤ 1/x^2 - 1/y^2 + 2*(x-y)/y^3 := by
  have h₁ : x*y^3 ≤ 81 := by
    calc
      _ ≤ 3*(3:ℝ)^3 := mul_le_mul ux (pow_le_pow_left₀ hy.le uy 3) (by positivity) (by norm_num)
      _ = _ := by norm_num
  have h₂ : x^2*y^2 ≤ 81 := by
    calc
      _ ≤ (3:ℝ)^2 * 3^2 := mul_le_mul (pow_le_pow_left₀ hx.le ux 2)
        (pow_le_pow_left₀ hy.le uy 2) (by positivity) (by norm_num)
      _ = _ := by norm_num
  have h₃ : (1:ℝ)/27 ≤ 2/(x*y^3) + 1/(x^2*y^2) := by
    have a : (2:ℝ)/81 ≤ 2/(x*y^3) := by
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h₁
    have b : (1:ℝ)/81 ≤ 1/(x^2*y^2) := by
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h₂
    linarith
  calc
    _ = (x-y)^2*(1/27) := by ring
    _ ≤ (x-y)^2*(2/(x*y^3) + 1/(x^2*y^2)) := mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)
    _ = _ := by field_simp; ring

theorem affine_part (d : ℝ) (hd : -1 ≤ d) :
    loss d (rate d) = (d-1)/4 + 1/(2+d)^2 := by
  rw [loss_formula d hd]
  have h : 0 < 2+d := by linarith
  field_simp
  ring

theorem join_gain (m k x y z : ℝ) (hm : 0 < m) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ux : x ≤ 3) (uy : y ≤ 3) (uz : z ≤ 3)
    (h : m*x+k*y = (m+k)*z) :
    m*k*(x-y)^2/(27*(m+k)) ≤ m/x^2 + k/y^2 - (m+k)/z^2 := by
  have a := mul_le_mul_of_nonneg_left (tangent x z hx hz ux uz) hm.le
  have b := mul_le_mul_of_nonneg_left (tangent y z hy hz uy uz) hk.le
  have h₁ : m*(2*(x-z)/z^3)+k*(2*(y-z)/z^3) = 0 := by
    field_simp
    linarith
  have h₂ : m*k*(x-y)^2/(27*(m+k)) = m*((x-z)^2/27)+k*((y-z)^2/27) := by
    have hp : 0 < m+k := by positivity
    field_simp
    nlinarith [congrArg (fun w : ℝ => w^2) (show m*x+k*y-(m+k)*z = 0 by linarith)]
  rw [h₂]
  simp only [div_eq_mul_inv] at *
  linarith

theorem local_price (m k n x y : ℝ) (hm : 0 < m) (hk : 0 < k)
    (ht : m+k ≤ n) (hs : 1 ≤ (m*k*(x-y))^2) :
    4/(27*n^3) ≤ m*k*(x-y)^2/(27*(m+k)) := by
  have hn : 0 < n := by linarith
  have hp : 0 < m+k := by positivity
  calc
    _ ≤ 1/(27*m*k*(m+k)) := by
      have h₁ : (m+k)^3 ≤ n^3 := pow_le_pow_left₀ hp.le ht 3
      have h₂ := mul_nonneg hp.le (sq_nonneg (m-k))
      field_simp
      nlinarith
    _ ≤ _ := by
      field_simp
      nlinarith

end
end RayDrive
