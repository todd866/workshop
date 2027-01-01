import Mathlib

/-! Finite algebra for CLOCK_RAY_COPY.md. The torus, phase flow, angular
interpretation of the pulse and Haar-law arguments are in the note. -/
namespace RayCopy
noncomputable section
open Finset

variable {I : Type*} [Fintype I]

def mix (H : I → I → ℝ) (b : I → ℝ) (j : I) : ℝ := ∑ i, b i * H i j

theorem parseval [DecidableEq I] (H : I → I → ℝ) (b : I → ℝ) (k : ℝ)
    (orth : ∀ i l, ∑ j, H i j * H l j = if i = l then k else 0) :
    ∑ j, mix H b j ^ 2 = k * ∑ i, b i ^ 2 := by
  calc
    _ = ∑ j, ∑ i, ∑ l, b i * b l * (H i j * H l j) := by
      apply sum_congr rfl
      intro j _
      simp only [mix, sq, sum_mul, mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro l _
      ring
    _ = ∑ i, ∑ l, b i * b l * ∑ j, H i j * H l j := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      simp [orth, mul_ite, sum_mul, sq, mul_comm k]

def supp (x : I → ℝ) : Finset I := univ.filter fun i => x i ≠ 0

theorem restrict_sq (x : I → ℝ) :
    ∑ i ∈ supp x, x i ^ 2 = ∑ i, x i ^ 2 := by
  apply sum_subset (filter_subset _ _)
  intro i hi h
  simp [hi] at h
  simp [h]

theorem one_column (H : I → I → ℝ) (b : I → ℝ) (j : I)
    (signs : ∀ i l, H i l ^ 2 = 1) :
    mix H b j ^ 2 ≤ (supp b).card * ∑ i, b i ^ 2 := by
  have h : mix H b j = ∑ i ∈ supp b, b i * H i j := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    simp [hi] at hn
    simp [hn]
  rw [h]
  simpa [signs, restrict_sq, mul_comm] using
    sum_mul_sq_le_sq_mul_sq (supp b) b (fun i => H i j)

theorem support_product [DecidableEq I] (H : I → I → ℝ) (b : I → ℝ) (k : ℝ)
    (signs : ∀ i l, H i l ^ 2 = 1)
    (orth : ∀ i l, ∑ j, H i j * H l j = if i = l then k else 0)
    (nonzero : 0 < ∑ i, b i ^ 2) :
    k ≤ ((supp (mix H b)).card : ℝ) * (supp b).card := by
  apply le_of_mul_le_mul_right _ nonzero
  rw [← parseval H b k orth, ← restrict_sq (mix H b), mul_assoc]
  simpa using sum_le_sum (s := supp (mix H b))
    (fun j _ => one_column H b j signs)

theorem support_sum (s t m : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hm : m^2 ≤ s*t) : 2*m ≤ s+t := by
  by_contra! h
  nlinarith [sq_nonneg (s-t), mul_pos (sub_pos.mpr h) (show 0 < 2*m+s+t by linarith)]

theorem pulse_cone (c u v : ℝ) (hc : 1 < c) (unit : u^2+v^2 = 1) :
    0 < c+u ∧ c^2*v^2 ≤ (c+u)^2+v^2 := by
  constructor
  · nlinarith [sq_nonneg (u+1), sq_nonneg v]
  · have h : (c+u)^2+v^2-c^2*v^2 = (1+c*u)^2 := by
      linear_combination (1-c^2)*unit
    nlinarith [sq_nonneg (1+c*u)]

theorem basin (H : I → ℝ) (x : I → ℝ) (y z d a L : ℝ)
    (hx : ∀ i, |H i * x i| ≤ d) (hy : |y| ≤ d) (hz : |z| ≤ a)
    (gap : a + (Fintype.card I + 1 : ℝ)*d < L) :
    |z+y-∑ i, H i * x i| < L := by
  have h : |∑ i, H i * x i| ≤ (Fintype.card I : ℝ)*d := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s := univ) (fun i _ => hx i)
  linarith [abs_sub (z+y) (∑ i, H i*x i), abs_add_le z y]

theorem relay (q u r : ℝ) (hq : 0 ≤ q)
    (step : q * u ≤ r) (e : ℝ) (he : |e| ≤ u) : |q*e| ≤ r := by
  rw [abs_mul, abs_of_nonneg hq]
  exact (mul_le_mul_of_nonneg_left he hq).trans step

theorem relative_error (p q : ℝ) (d : ℝ) (hp : |p| ≤ d) (hq : |q| ≤ d) :
    |p-q| ≤ 2*d := by linarith [abs_sub p q]

theorem uniform_rotation (p q t : ℝ) : (p+t) - (q+t) = p-q := by ring

theorem residual (H p q w v : I → ℝ) (u r t : ℝ) :
    (u+t*(r+∑ i, H i * (w i-v i))) - r*t -
       ∑ i, H i * ((p i+w i*t)-(q i+v i*t)) = u - ∑ i, H i * (p i-q i) := by
  have h : ∀ i, H i * ((p i+w i*t)-(q i+v i*t)) =
      H i * (p i-q i) + t*(H i*(w i-v i)) := by intro i; ring
  simp_rw [h, sum_add_distrib, ← mul_sum]
  ring

theorem basin_norm (h x : I → ℝ) (a y M : ℝ)
    (hM : 0 < M) (energy : (1 + ∑ i, h i ^ 2)*(y^2 + ∑ i, x i ^ 2) < M^2)
    (fit : |a| + M ≤ Real.pi/2) :
    |a + (y - ∑ i, h i*x i)| < Real.pi/2 := by
  have cs := sum_mul_sq_le_sq_mul_sq univ h x
  have inner := sum_nonneg (s := univ) (fun i _ => sq_nonneg (x i + y*h i))
  have expand : ∀ i, (x i + y*h i)^2 =
      x i ^ 2 + (2*y)*(h i*x i) + y^2*h i^2 := by intro i; ring
  simp_rw [expand, sum_add_distrib, ← mul_sum] at inner
  have hsq : (y - ∑ i, h i*x i)^2 < M^2 := by nlinarith
  have hab : |y - ∑ i, h i*x i| < M := by
    rw [abs_lt]; constructor <;> nlinarith [sq_nonneg (y - ∑ i, h i*x i)]
  linarith [abs_add_le a (y - ∑ i, h i*x i)]

theorem normal_feedback [DecidableEq I] {J : Type*} [Fintype J]
    (A : I → J → ℝ) (w : J → ℝ) (f : I → ℝ) (i : I) (N k : ℝ)
    (positive : 0 < N)
    (gram : ∀ l, ∑ j, A i j * A l j = if i = l then N else 0) :
    (∑ j, A i j * (w j - k/N * ∑ l, A l j * f l)) =
      (∑ j, A i j * w j) - k*f i := by
  have proj : (∑ j, A i j * (k/N * ∑ l, A l j * f l)) = k*f i := by
    calc
      _ = ∑ l, (k/N*f l) * ∑ j, A i j * A l j := by
        rw [show (∑ l, (k/N*f l) * ∑ j, A i j * A l j) =
          ∑ l, ∑ j, (k/N*f l) * (A i j * A l j) by simp_rw [mul_sum], sum_comm (f := fun l j => (k/N*f l) * (A i j * A l j))]
        simp_rw [mul_sum]
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro l _
        ring
      _ = _ := by
        simp [gram, mul_ite]
        field_simp [positive.ne']
  simp only [mul_sub, sum_sub_distrib, proj]

theorem gram_entry (u v k : ℝ) (h : u = k*v) :
    u + u + v + v = 2*(k+1)*v := by rw [h]; ring

end
end RayCopy
