import Mathlib

/- Algebra used in CLOCK_RAY_CHOIR.md. The graph dynamics, integral
   identities, asymptotic analysis and continuum bath are written proofs. -/
namespace RayChoir
noncomputable section
open Finset

theorem edgeSum (a b u v k : ℝ) :
    ((a-b)+2*k*(a-b)*(u+v)) + ((b-a)+2*k*(b-a)*(u+v)) = 0 := by ring

theorem edgeWork (a b u v p q k : ℝ) :
    ((a-b)+2*k*(a-b)*(u+v))*(p-q) =
      (a-b)*(p-q) + u*k*(2*(a-b)*(p-q)) + v*k*(2*(a-b)*(p-q)) := by ring

theorem localSquare (a b k : ℝ) :
    (a+k*b)^2/2 = a^2/2 + k*a*b + k^2*b^2/2 := by ring

theorem shift (a b t k : ℝ) :
    (a+t+k*b)^2/2 - (a+k*b)^2/2 = t*(a+k*b)+t^2/2 := by ring

theorem doubleCount {ι : Type} (I : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ I, ((a i-b i)^2 + (b i-a i)^2)) = 2 * ∑ i ∈ I, (a i-b i)^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem port (a b : ℝ) : (a-b)*(a+b) = a^2-b^2 := by ring

theorem reversal (a b : ℝ) : -b - -a = a-b ∧ -b + -a = -(a+b) := by
  constructor <;> ring

theorem velocityLoss (v w : ℝ) : -(v-w)*v - (w-v)*w = -(v-w)^2 := by ring

theorem transverseForce (e l k y b j s : ℝ) (he : 0 ≤ e) (hl : 0 ≤ l)
    (hk : 0 ≤ k) (hy : 0 ≤ y) (hu : y ≤ 2*e)
    (hb : b ≤ 2*l*y^2) (hj : j ≤ 4*l*y) (hs : s ≤ k*(b+j*e)) :
    s ≤ 8*k*l*e*y := by
  have h : b+j*e ≤ 8*l*e*y := by
    nlinarith [mul_le_mul_of_nonneg_right hj he,
      mul_le_mul_of_nonneg_right hu (mul_nonneg hl hy)]
  exact hs.trans ((mul_le_mul_of_nonneg_left h hk).trans_eq (by ring))

theorem gain (v w f c : ℝ) (hv : 0 ≤ v) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hw : w^2 ≤ v^2+w*f) (hb : v ≤ c*f) : w ≤ (1+c)*f := by
  by_contra! h
  have t : 0 ≤ c*f := mul_nonneg hc hf
  have u : c*f < w-f := by linarith
  nlinarith [mul_lt_mul_of_pos_left u (show 0 < w by linarith),
    mul_le_mul_of_nonneg_right hb hv,
    mul_le_mul_of_nonneg_right (show v ≤ w by linarith) t]

theorem response (d x y u v : ℝ)
    (hu : 2*u = (1+2*d)*x-d*y) (hv : 2*v = (1+2*d)*y+d*x)
    (hr : 2*d*u-v-(1+d)*y = 1) (hi : 2*d*v+u+(1+d)*x = 0) :
    d*(1+4*d)*x-(3+4*d+2*d^2)*y = 2 ∧
    d*(1+4*d)*y+(3+4*d+2*d^2)*x = 0 := by
  constructor
  · linear_combination 2*hr - 2*d*hu + hv
  · linear_combination 2*hi - 2*d*hv - hu

theorem eliminate (a b x y : ℝ) (hr : a*x-b*y = 2) (hi : a*y+b*x = 0) :
    (a^2+b^2)*x = 2*a := by
  linear_combination a*hr + b*hi

theorem positiveCoefficient (d x : ℝ) (hd : 0 < d)
    (hx : ((d*(1+4*d))^2+(3+4*d+2*d^2)^2)*x = 2*(d*(1+4*d))) :
    0 < d*x := by
  have hp : 0 < ((d*(1+4*d))^2+(3+4*d+2*d^2)^2)*x := hx.symm ▸ by positivity
  exact mul_pos hd (pos_of_mul_pos_right hp (by positivity))

theorem modalFloor {ι : Type} (I : Finset ι) (w z : ι → ℝ) (m : ℝ)
    (h : ∀ i ∈ I, m ≤ z i) :
    m*(∑ i ∈ I, (w i)^2) ≤ ∑ i ∈ I, z i*(w i)^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)

theorem errorBudget (Y U δ E : ℝ) (hy : 0 ≤ Y) (hd : 0 ≤ δ) (ht : δ < 1)
    (hu : U ≤ δ*Y) (hb : Y ≤ E+U) :
    U*(Y+E)*(1-δ)^2 ≤ E^2*δ*(2-δ) := by
  have h : Y*(1-δ) ≤ E := by nlinarith
  have he : 0 ≤ E := le_trans (by positivity : 0 ≤ Y*(1-δ)) h
  have a : U*(1-δ) ≤ δ*E := by
    nlinarith [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr ht.le),
      mul_le_mul_of_nonneg_left h hd]
  have b : (Y+E)*(1-δ) ≤ E*(2-δ) := by linarith
  have m := mul_le_mul a b (by positivity) (by positivity)
  nlinarith

theorem twoSite (x : ℝ) (h : (18^2+19^2)*x = 2*18) : 2*x = 72/685 := by
  linarith

theorem smallKick :
    let δ : ℝ := 24/500
    72/685 - (1/2)*δ*(2-δ)/(1-δ)^2 > 53/1000 := by norm_num

theorem detuning (a b x y u : ℝ) (hd : a ≠ b)
    (ha : u+a*x = 0) (hb : u+b*y = 0) (hs : x = y) : x = 0 := by
  have h : (a-b)*x = 0 := by rw [← hs] at hb; nlinarith
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hd)

end
end RayChoir
