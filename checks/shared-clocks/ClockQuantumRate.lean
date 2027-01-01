import Mathlib

/-! Checks for CLOCK_QUANTUM_RATE.md. The continuum Fock construction and
    asymptotic estimates are analytic inputs, not postulated axioms here. -/
namespace ClockQuantumRate
open Filter Topology
noncomputable section

/-- Differentiate the symmetric Fourier kernel of C_z. This identity
    is per ordered pair, before taking any infinite-mode limit. -/
theorem compatible (n m h f g d e : ℂ) :
    m*((-n^2*f-h*d)*g + d*(e+h*g)) +
    n*((d+h*f)*e + f*(-m^2*g-h*e)) =
    (n+m)*(d*e-n*m*f*g) := by ring

theorem opposite_cancellation (n m h f g u v : ℂ) :
    m*((-Complex.I*n-h)*f+u)*g + n*f*((Complex.I*m-h)*g+v) =
    -(n+m)*h*f*g + m*u*g + n*f*v := by ring

theorem boundary_term (p q t : ℝ) (ht : t ≠ 0) :
    (p-q/(2*t))^2 = p^2-q^2/(4*t^2) - (p*q/t-q^2/(2*t^2)) := by
  field_simp
  ring

theorem wronskian (x y p q n : ℝ) :
    (p^2+q^2+n^2*(x^2+y^2))^2 -
      ((p^2-q^2+n^2*(x^2-y^2))^2 + (2*p*q+2*n^2*x*y)^2) =
    4*n^2*(x*q-y*p)^2 := by ring

theorem reverse_triangle {a b c d : ℝ} (ha : 0 ≤ a)
    (hab : |b| ≤ a) (hcd : |d| ≤ c) :
    (a*c-b*d)^2 ≥ (a^2-b^2)*(c^2-d^2) ∧ 0 ≤ a*c-b*d := by
  constructor
  · nlinarith [sq_nonneg (a*d-b*c)]
  · have h := mul_le_mul hab hcd (abs_nonneg _) ha
    rw [← abs_mul] at h
    exact sub_nonneg.mpr ((le_abs_self _).trans h)

/-- Algebra of the paired squeeze, with both signs of the momentum.
    x=cosh r, y=sinh r, b the signed pairing coefficient. -/
theorem squeeze (w x y u v pair : ℝ) (h : x^2-y^2 = 1) :
    let a := w*(x^2+y^2)
    let b := 2*w*x*y
    let dressed := x^2*(u+v) + y^2*(u+v+2) + 2*x*y*pair
    a*(u+v) + b*pair = w*dressed + (w-a) := by
  dsimp
  linear_combination w*h

theorem displacement {a w b : ℝ} (h : a^2-w^2 = b^2) (hp : 0 < a+w) :
    a-w = b^2/(a+w) ∧ (a-w)/(a+w) = (b/(a+w))^2 := by
  have he : a-w = b^2/(a+w) := (eq_div_iff hp.ne').mpr (by linarith)
  exact ⟨he, by rw [he]; field_simp⟩

theorem geometric {a w b : ℝ} (h : a^2-w^2 = b^2)
    (hw : 0 < w) (ha : w ≤ a) :
    let p := (a-w)/(a+w)
    0 ≤ p ∧ p < 1 ∧ 2*w*p/(1-p) = a-w ∧ (2*w)^2*p/(1-p)^2 = b^2 := by
  have hp : 0 < a+w := by linarith
  have hl : (a-w)/(a+w) < 1 := (div_lt_one hp).mpr (by linarith)
  refine ⟨div_nonneg (sub_nonneg.mpr ha) hp.le, hl, ?_, ?_⟩
  · rw [div_eq_iff (sub_pos.mpr hl).ne']; field_simp; ring
  · rw [div_eq_iff (pow_ne_zero 2 (sub_pos.mpr hl).ne')]
    field_simp
    linear_combination 4*w^2*h

/-- The square-summability test is insensitive to the controlled
    remainder in the pair coefficient. -/
theorem same_variance_class (b l e : ℕ → ℝ) (he : Summable fun n => e n ^ 2)
    (h : ∀ n, |b n-l n| ≤ e n) :
    (Summable fun n => b n ^ 2) ↔ (Summable fun n => l n ^ 2) := by
  have h₁ : ∀ n, (b n-l n)^2 ≤ e n^2 := by
    intro n
    simpa using pow_le_pow_left₀ (abs_nonneg _) (h n) 2
  constructor
  · intro hs
    exact Summable.of_nonneg_of_le (fun n => sq_nonneg (l n))
      (fun n => show l n^2 ≤ 2*(b n^2+e n^2) by
        nlinarith [h₁ n, sq_nonneg (l n-2*b n)]) ((hs.add he).mul_left 2)
  · intro hs
    exact Summable.of_nonneg_of_le (fun n => sq_nonneg (b n))
      (fun n => show b n^2 ≤ 2*(l n^2+e n^2) by
        nlinarith [h₁ n, sq_nonneg (b n-2*l n)]) ((hs.add he).mul_left 2)

theorem ground_bounds {a w b j K : ℝ} (hp : 0 < j) (hj : j ≤ w) (ha : w ≤ a)
    (hk : a ≤ K*j) (h : a^2-w^2 = b^2) :
    b^2/(2*K*j) ≤ a-w ∧ a-w ≤ b^2/(2*j) := by
  have hn : 0 < a+w := by linarith
  rw [(displacement h hn).1]
  constructor
  · exact div_le_div_of_nonneg_left (sq_nonneg _) hn (by linarith)
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)

/-- The sign change scale follows only after concentration of the
    nonnegative part of the spectral reading has been established. -/
theorem competition (signal shift observed err : ℝ)
    (h : |observed + shift - signal| ≤ err) :
    (signal+err < shift → observed < 0) ∧ (shift+err < signal → 0 < observed) := by
  rw [abs_le] at h
  constructor <;> intro <;> linarith

theorem crossover (signal shift seen scale width : ℕ → ℝ) (r c d : ℝ)
    (ha : ∀ n, 0 < scale n)
    (hr : Tendsto (fun n => (seen n + shift n)/scale n) atTop (𝓝 r))
    (hc : Tendsto (fun n => shift n/width n) atTop (𝓝 c))
    (hd : Tendsto (fun n => width n/scale n) atTop (𝓝 d))
    (hw : ∀ n, 0 < width n) (hs : ∀ n, signal n = seen n/scale n) :
    Tendsto signal atTop (𝓝 (r-c*d)) := by
  refine (hr.sub (hc.mul hd)).congr ?_
  intro n
  rw [hs]
  have hw' := hw n
  have ha' := ha n
  field_simp
  ring

theorem absolute_residual {r x : ℝ} (hr : 0 ≤ r) : (|x|-r)^2 ≤ (x-r)^2 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx]
    nlinarith

theorem norm_certificate {ε v a : ℝ} (he : 0 < ε) (h : ε ≤ |v-a|) :
    1 ≤ (v-a)^2/ε^2 := by
  rw [le_div_iff₀ (by positivity), one_mul]
  simpa using pow_le_pow_left₀ he.le h 2

theorem contrast_sign (θ v w x y : ℝ) :
    (v^2+2*θ*v*w+w^2) - (x^2+2*θ*x*y+y^2) =
    (v^2+w^2-x^2-y^2) + 2*θ*(v*w-x*y) := by ring

theorem harmonic_choice {p q : ℂ} (hp : p ≠ 0) :
    p-q ≠ 0 ∨ p+q ≠ 0 := by
  by_contra! h
  apply hp
  linear_combination h.1/2 + h.2/2

/-- Derivative of t B + f d is B, including the boundary term. -/
theorem primitive (t n f d : ℂ) (ht : t ≠ 0) :
    let fp := d+f/(2*t)
    let dp := -n^2*f-d/(2*t)
    let B := d^2+n^2*f^2
    B + t*(2*d*dp + 2*n^2*f*fp) + fp*d + f*dp = B := by
  dsimp
  field_simp
  ring

/-- A moving threshold split used for a single large spectral jump. -/
theorem jump_cover {s big x ε : ℝ} (hs : s ≤ ε*x) (ht : x ≤ s+big) :
    (1-ε)*x ≤ big := by linarith

theorem sign_tail {p a b : ℕ → ℝ} (h : ∀ n, 0 ≤ p n ∧ p n ≤ a n+b n)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto p atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ha.add hb : Tendsto (fun n => a n+b n) atTop (𝓝 0))
    (fun n => (h n).1) (fun n => (h n).2)

theorem rate_shift {signal noise shift : ℕ → ℝ}
    (h : ∀ n, signal n = noise n-shift n) {K : ℝ}
    (hk : ∀ n, noise n ≤ K) (hs : Tendsto shift atTop atTop) :
    Tendsto signal atTop atBot := by
  apply tendsto_atBot.2
  intro b
  filter_upwards [tendsto_atTop.1 hs (K-b)] with n hn
  linarith [h n, hk n]

/-- A scalar test of time-slicing. A variance asymptotic at a single
    interval is turned into a sum with a uniform per-length remainder. -/
theorem sum_errors {ι : Type*} (s : Finset ι) (x y w : ι → ℝ) (ε : ℝ)
    (h : ∀ i ∈ s, |x i-y i| ≤ ε*w i) :
    |∑ i ∈ s, x i - ∑ i ∈ s, y i| ≤ ε * ∑ i ∈ s, w i := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

end
end ClockQuantumRate

#print axioms ClockQuantumRate.compatible
#print axioms ClockQuantumRate.opposite_cancellation
#print axioms ClockQuantumRate.boundary_term
#print axioms ClockQuantumRate.wronskian
#print axioms ClockQuantumRate.reverse_triangle
#print axioms ClockQuantumRate.squeeze
#print axioms ClockQuantumRate.displacement
#print axioms ClockQuantumRate.geometric
#print axioms ClockQuantumRate.same_variance_class
#print axioms ClockQuantumRate.ground_bounds
#print axioms ClockQuantumRate.competition
#print axioms ClockQuantumRate.crossover
#print axioms ClockQuantumRate.absolute_residual
#print axioms ClockQuantumRate.norm_certificate
#print axioms ClockQuantumRate.contrast_sign
#print axioms ClockQuantumRate.harmonic_choice
#print axioms ClockQuantumRate.primitive
#print axioms ClockQuantumRate.jump_cover
#print axioms ClockQuantumRate.sign_tail
#print axioms ClockQuantumRate.rate_shift
#print axioms ClockQuantumRate.sum_errors
