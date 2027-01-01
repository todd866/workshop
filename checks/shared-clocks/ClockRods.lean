import Mathlib

/-! Clock and reference rods in a spatially flat expanding solution.
See CLOCK_RODS.md for the continuum action and the symmetry reduction. -/
namespace ClockRods
open Finset
noncomputable section

/-- The matter bracket contracts the same way for any symmetric kinetic
matrix, including mixtures of reference and probe fields. -/
theorem flux {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (u x : ι → ℝ)
    (h : ∀ i j, M i j = M j i) :
    ∑ i, u i * (∑ j, M i j * x j) =
      ∑ i, (∑ j, M i j * u j) * x i := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h j i]
  ring

/-- Each copy carries the same clock dependence and opposite rod current. -/
theorem mirror (r k v τ x y a b : ℝ) :
    let ex := τ*a+v*k*y
    let ey := τ*b-v*k*x
    let fx := τ*a+(-v)*k*(-y)
    let fy := τ*(-b)-(-v)*k*x
    (fx = ex ∧ fy = -ey) ∧
    v*(ex*a+ey*b) + (-v)*(fx*a+fy*(-b)) = 0 ∧
    r*k*((-ex*y+ey*x)+(-fx*(-y)+fy*x)) = 0 := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

/-- Conformal energy conservation for a traceless isotropic source. -/
theorem radiation {a r : ℝ → ℝ} {t da dr : ℝ}
    (ha : HasDerivAt a da t) (hr : HasDerivAt r dr t)
    (continuity : a t*dr+4*da*r t = 0) :
    HasDerivAt (fun s => a s^4*r s) 0 t := by
  convert (ha.pow 4).mul hr using 1
  norm_num
  linear_combination -(a t)^3 * continuity

/-- Component of the right side of the second-order clock equation.
T is the clock, τ is its conformal velocity, b and a are a component
of probe velocity and acceleration. j is the corresponding component
of k d J q, and h combines the spatial and mass terms. -/
def source (T τ j h b a : ℝ → ℝ) (t : ℝ) :=
  T t*(j t)^2 + h t*b t - (2*τ t*b t-T t*j t)*a t

def jet (f g j : ℝ) := j*(5*f+7*g) - (4*f+6*g)*(f+g)

theorem differentiate {T τ j h b a : ℝ → ℝ} {f g z dt dj dh da : ℝ}
    (t0 : T 0 = 0) (r0 : τ 0 = 1) (b0 : b 0 = 0)
    (a0 : a 0 = z-f-g) (j0 : j 0 = z) (h0 : h 0 = 2*f+4*g)
    (ht : HasDerivAt T 1 0) (hr : HasDerivAt τ dt 0)
    (hj : HasDerivAt j dj 0) (hh : HasDerivAt h dh 0)
    (hb : HasDerivAt b (a 0) 0) (ha : HasDerivAt a da 0) :
    HasDerivAt (source T τ j h b a) (jet f g z) 0 := by
  have H := ((ht.mul (hj.pow 2)).add (hh.mul hb)).sub
    ((((hr.const_mul 2).mul hb).sub (ht.mul hj)).mul ha)
  convert H using 1
  · rfl
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, jet, t0, r0, b0, a0, j0, h0]
  ring

/-- A component vector in the frame (e1,e2), (e1,e2) for q1=A e1,
q2=σ A e2. Spatial stiffness is diagonal, with mass mixing g. -/
def pairJet (σ A k d₁ d₂ K₁ K₂ B₁ B₂ g : ℝ) :=
    jet (K₁*A) (B₁*A) 0 +
    jet 0 (g*σ*A) (k*d₁*A) +
    jet 0 (g*A) (-k*d₂*σ*A) +
    jet (K₂*σ*A) (B₂*σ*A) 0

theorem handedness (A k d₁ d₂ K₁ K₂ B₁ B₂ g : ℝ) :
    pairJet 1 A k d₁ d₂ K₁ K₂ B₁ B₂ g -
    pairJet (-1) A k d₁ d₂ K₁ K₂ B₁ B₂ g =
    14*k*g*A^2*(d₁-d₂) := by
  unfold pairJet jet
  ring

theorem clock_split {A k d₁ d₂ K₁ K₂ B₁ B₂ g D m xp xm : ℝ}
    (hd : D ≠ 0)
    (hp : D*xp=m*pairJet 1 A k d₁ d₂ K₁ K₂ B₁ B₂ g)
    (hm : D*xm=m*pairJet (-1) A k d₁ d₂ K₁ K₂ B₁ B₂ g) :
    xp-xm = 14*m*k*g*A^2*(d₁-d₂)/D := by
  apply (eq_div_iff hd).mpr
  linear_combination hp - hm + m * (handedness A k d₁ d₂ K₁ K₂ B₁ B₂ g)

/-- Differentiate the clock equation along a solution with initial T''=0. -/
theorem on_solution {ι : Type*} [Fintype ι] {D acceleration : ℝ → ℝ}
    {m dD x : ℝ} {S : ι → ℝ → ℝ} {w : ι → ℝ}
    (hs : ∀ i, HasDerivAt (S i) (w i) 0)
    (hd : HasDerivAt D dD 0)
    (ha : HasDerivAt acceleration x 0)
    (zero : acceleration 0 = 0)
    (eqn : ∀ᶠ t in nhds (0 : ℝ), D t * acceleration t = m * ∑ i, S i t) :
    D 0*x = m*∑ i, w i := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hs i)
  have h := (hd.mul ha).unique ((hsum.const_mul m).congr_of_eventuallyEq eqn)
  simpa [zero] using h

theorem probe_action (s dotφ grad v c g : ℝ) (h : 0 < s) :
    s^4*(((-dotφ/s^2 + v*grad/s^2)^2 -
      c^2*(1/s^2*((-dotφ^2+g)/s^2) + (-dotφ/s^2)^2))/2) =
    ((dotφ-v*grad)^2-c^2*g)/2 := by
  field_simp
  ring

/-- Frozen principal symbol after removing the two longitudinal probe
combinations at the symmetric initial slice. -/
theorem ratio_bound {s y : ℝ} (hs : 0 ≤ s) (hl : s < 1) (hy : 1 ≤ y) :
    y / (y-s) ≤ 1 / (1-s) := by
  apply (div_le_div_iff₀ (by linarith : 0 < y-s) (by linarith : 0 < 1-s)).mpr
  nlinarith

theorem initial_cone {y : ℝ} (hy : 1 ≤ y) :
    0 < 4953/512*y - 803/256 -
      (2*(1/8)^2*(1+1/4)^2)*(y/(y-1/4)) -
      (2*(1/8)^2*(1+9/16)^2)*(y/(y-9/16)) := by
  have h1 := ratio_bound (s:=1/4) (by norm_num) (by norm_num) hy
  have h2 := ratio_bound (s:=9/16) (by norm_num) (by norm_num) hy
  linarith

theorem example_split :
    14*(6:ℝ)*1*(-1)*(1/8)^2*(1/8-(-1/8))/(4953/512) = -56/1651 := by
  norm_num

end
end ClockRods
#print axioms ClockRods.flux
#print axioms ClockRods.mirror
#print axioms ClockRods.radiation
#print axioms ClockRods.differentiate
#print axioms ClockRods.handedness
#print axioms ClockRods.clock_split
#print axioms ClockRods.on_solution
#print axioms ClockRods.probe_action
#print axioms ClockRods.ratio_bound
#print axioms ClockRods.initial_cone
#print axioms ClockRods.example_split
