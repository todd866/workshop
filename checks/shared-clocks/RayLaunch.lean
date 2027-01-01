import Mathlib

/- Scalar and finite-population proofs for CLOCK_RAY_LAUNCH.md.
   Handover, dynamics and the limit assumptions are described in the note. -/
namespace RayLaunch
open Finset

noncomputable def stroke (a b u v : ℝ) := 2*(a*u + b*v)
noncomputable def residual (k t T : ℝ) := (1+k)*t-T
noncomputable def lift (k t T : ℝ) :=
  5*(k*t*(T-t)-(T-t)^2/2)

theorem paired (u v : ℝ) : u-v+(-u)-(-v) = 0 := by ring

theorem contact {u v p : ℝ} (hv : 0 ≤ v)
    (hp : |p|/2 ≤ u-v) :
    |u-v+p/2| + |u+v+p/2| + |-u-v+p/2| + |-u+v+p/2| = 4*u := by
  have h₁ := le_abs_self p
  have h₂ := neg_le_abs p
  rw [abs_of_nonneg (show 0 ≤ u-v+p/2 by linarith),
      abs_of_nonneg (show 0 ≤ u+v+p/2 by linarith),
      abs_of_nonpos (show -u-v+p/2 ≤ 0 by linarith),
      abs_of_nonpos (show -u+v+p/2 ≤ 0 by linarith)]
  ring

theorem raw (a b u v : ℝ) :
    b*(2*u+2*v)+(a-b)/2*(4*u) = stroke a b u v := by
  unfold stroke
  ring

theorem advance {a b : ℝ} (h : a^2+b^2=10) (u v f : ℝ) :
    stroke a b (u+a*f/4) (v+b*f/4) = stroke a b u v + 5*f := by
  unfold stroke
  linear_combination f/2 * h

theorem kinetic {a b : ℝ} (h : a^2+b^2=10) (r : ℝ) :
    4*((a*r/4)^2+(b*r/4)^2) = 5*r^2/2 := by
  linear_combination r^2/4 * h

theorem source {k t Y H : ℝ} (h : Y + 5*k*t^2/2 = H) :
    k*(H-Y) = 5*(k*t)^2/2 := by
  linear_combination -k*h

theorem delay {k t Y : ℝ} (hk : 0 < k) (ht : 0 ≤ t) (hy : 0 ≤ Y)
    (h : (k*t)^2=1-2*k*Y/5) :
    0 ≤ 1/k-t ∧ 1/k-t ≤ 2*Y/5 := by
  have hkt : k*t ≤ 1 := by nlinarith [mul_nonneg hk.le hy]
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ hk).mpr (by linarith))
  · have ha : (k*t)^2 ≤ k*t := by
      nlinarith [mul_nonneg (mul_nonneg hk.le ht) (sub_nonneg.mpr hkt)]
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hk).mpr
    nlinarith

theorem energy (k t T : ℝ) :
    lift k t T + 5*(residual k t T)^2/2 = 5*(k*t)^2/2 := by
  unfold lift residual
  ring

theorem work (k t T : ℝ) :
    lift k t T = 5*((1+k)*T)*t - 5*(k+1/2)*t^2-5*T^2/2 := by
  unfold lift
  ring

theorem total {ι : Type} (I : Finset ι) (x : ι → ℝ) (k T : ℝ) :
    ∑ i ∈ I, lift k (x i) T =
    5*((1+k)*T)*(∑ i ∈ I, x i) - 5*(k+1/2)*(∑ i ∈ I, (x i)^2) -
      (I.card:ℝ)*(5*T^2/2) := by
  simp_rw [work]
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]

theorem sameEnergy {ι : Type} (I : Finset ι) (x y : ι → ℝ)
    (h : ∑ i ∈ I, (x i)^2 = ∑ i ∈ I, (y i)^2) (k T : ℝ) :
    (∑ i ∈ I, lift k (x i) T) - (∑ i ∈ I, lift k (y i) T) =
      5*((1+k)*T)*((∑ i ∈ I, x i)-(∑ i ∈ I, y i)) := by
  rw [total, total, h]
  ring

theorem scatter {ι : Type} (I : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, (x i-x j)^2) =
      2*((I.card:ℝ)*(∑ i ∈ I,(x i)^2)-(∑ i ∈ I,x i)^2) := by
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  rw [← mul_sum]
  ring

theorem contest {ι : Type} (I : Finset ι) (x y : ι → ℝ)
    (h : ∑ i ∈ I, (x i)^2 = ∑ i ∈ I, (y i)^2)
    (hx : 0 ≤ ∑ i ∈ I, x i) (hy : 0 ≤ ∑ i ∈ I, y i)
    {k T : ℝ} (hk : 0 < k) (ht : 0 < T) :
    (∑ i ∈ I, lift k (y i) T) < (∑ i ∈ I, lift k (x i) T) ↔
    (∑ i ∈ I, ∑ j ∈ I, (x i-x j)^2) < (∑ i ∈ I, ∑ j ∈ I, (y i-y j)^2) := by
  rw [← sub_pos, sameEnergy I x y h, scatter, scatter, h,
      mul_pos_iff_of_pos_left (by positivity : 0 < 5*((1+k)*T)), sub_pos]
  constructor
  · intro hs
    nlinarith
  · intro hs
    by_contra! hn
    nlinarith

theorem slip (a k t u T : ℝ) :
    a/2*(residual k t T - residual k u T) = a/2*(1+k)*(t-u) := by
  unfold residual
  ring

theorem timingCost {ι : Type} (I : Finset ι) (x : ι → ℝ) (k T : ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, (residual k (x i) T - residual k (x j) T)^2) =
    (1+k)^2*(∑ i ∈ I, ∑ j ∈ I, (x i-x j)^2) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  unfold residual
  ring

theorem early {k t T : ℝ} (h : t < T) (forward : T-t < k*t) :
    0 < lift k t T := by
  unfold lift
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr forward)]

theorem lead {u v k T : ℝ} (hu : u < v) (hk : 0 < k) :
    residual k u T < residual k v T := by
  unfold residual
  nlinarith

theorem meanSwitch {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (h : x^2+y^2=2*c^2) (hxy : x < y) : x < c ∧ c < y ∧ x+y < 2*c := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hh
    nlinarith
  · by_contra! hh
    nlinarith
  · by_contra! hh
    nlinarith [sq_pos_of_pos (sub_pos.mpr hxy)]

theorem tangent {r t S : ℝ} (hr : 0 < r) (hs : 0 < S) :
    S*t ≤ S*r + S/(2*r)*(t^2-r^2) := by
  field_simp
  nlinarith [sq_nonneg (t-r)]

theorem activeGain {k T x y : ℝ} (hy : y < x)
    (h : (1+k)*T < (k+1/2)*(x+y)) :
    lift k x T < lift k y T := by
  rw [work, work]
  nlinarith [mul_pos (sub_pos.mpr hy) (sub_pos.mpr h)]

theorem beatsRival {W x y : ℝ} (hx : W/2 < x) (hy : W = x+y) :
    y < x := by linarith

theorem secant {k t u r : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hk : 0 < k) :
    lift k u t ≤ lift k r t + (5*((1+k)*t)/(2*r) - 5*(k+1/2))*(u^2-r^2) := by
  rw [work, work]
  linarith [tangent (t := u) hr (show 0 < 5*((1+k)*t) by positivity)]

end RayLaunch
