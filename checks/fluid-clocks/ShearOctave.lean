import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite parts of the octave sampling argument. H is the log of the direct
heat overlap. The hypotheses on its supporting lines and the uniform
comparison to the actual log response are proved on paper. -/
namespace ShearOctave
noncomputable section

def level (H : ℝ → ℝ) (k z : ℝ) := H z - k^2 / z

/-- A tangent of slope -q² at z, evaluated at y. -/
def Support (H : ℝ → ℝ) (z q y : ℝ) : Prop :=
  H z - q^2 * (y-z) ≤ H y

/-- One inequality yields both sides of the covering argument. -/
theorem tangent {H : ℝ → ℝ} {q k z y : ℝ} (hz : 0 < z) (hy : 0 < y)
    (h : Support H z q y) :
    (k-q*z)^2/z - (k-q*y)^2/y ≤ level H k y - level H k z := by
  have e : (k-q*z)^2/z - (k-q*y)^2/y =
      k^2/z - k^2/y - q^2*(y-z) := by field_simp; ring
  rw [e]
  unfold level
  unfold Support at h
  linarith

/-- A good snapshot must be close to its tangent's preferred frequency. -/
theorem necessary {H : ℝ → ℝ} {q k z L : ℝ} (hz : 0 < z) (hk : 0 < k)
    (hq : 0 < q) (h : Support H z q (k/q))
    (good : level H k (k/q) - level H k z ≤ L) :
    (k-q*z)^2 ≤ L*z := by
  have b := (tangent hz (div_pos hk hq) h (k := k)).trans good
  rw [show q*(k/q) = k by field_simp, sub_self, zero_pow (by decide : 2 ≠ 0),
      zero_div, sub_zero] at b
  exact (div_le_iff₀ hz).mp b

/-- A sample near a stationary maximum has loss bounded from above. -/
theorem sufficient {H : ℝ → ℝ} {q k z y : ℝ} (hz : 0 < z) (hy : 0 < y)
    (h : Support H z q y) (peak : k = q*z) :
    level H k z - level H k y ≤ (k-q*y)^2/y := by
  have b := tangent hz hy h (k := k)
  rw [peak, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div] at b
  rw [peak]
  linarith

theorem square_grid {q k u v : ℝ} (hv : 0 < v) (peak : k = q*u^2) :
    (k-q*v^2)^2/v^2 = q^2*(1+u/v)^2*(u-v)^2 := by
  rw [peak]
  field_simp
  ring

/-- Two values of an approximate log response cost at most twice
the uniform error in their difference. -/
theorem transfer {x y u v e L : ℝ} (hx : |x-u| ≤ e) (hy : |y-v| ≤ e)
    (h : x-y ≤ L) : u-v ≤ L+2*e := by
  linarith [(abs_le.mp hx).1, (abs_le.mp hy).2]

theorem span {i j b w : ℝ} (hi : (i-b)^2 ≤ w) (hj : (j-b)^2 ≤ w) :
    (j-i)^2 ≤ 4*w := by
  nlinarith [sq_nonneg (i+j-2*b)]

theorem separate {i j b w : ℝ} (hi : (i-b)^2 ≤ w) (hj : (j-b)^2 ≤ w)
    (small : 4*w < 1) (gap : 1 ≤ j-i) : False := by
  nlinarith [span hi hj]

theorem root_span {x y w d : ℝ} (hd : 0 < d) (h : d ≤ (x+y)^2)
    (p : (y^2-x^2)^2 ≤ 4*w) : (y-x)^2 ≤ 4*w/d := by
  apply (le_div_iff₀ hd).mpr
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  rwa [show (y-x)^2*(x+y)^2 = (y^2-x^2)^2 by ring]

/-- With ordered square-root frequency bands, each shot covers at
most width W and the next gap to a mode is at most g. -/
theorem cover_length {n : ℕ} (x : ℕ → ℝ) (W g : ℝ)
    (step : ∀ i < n, x (i+1) - x i ≤ W + g) :
    x n - x 0 ≤ (n : ℝ)*(W+g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    rw [Nat.cast_succ]
    linarith [step n (Nat.lt_succ_self _)]

/-- Bad integer gaps cannot be frequent if their q drops telescope. -/
theorem scarce {ι : Type} (s : Finset ι) (drop : ι → ℝ) (d c : ℝ)
    (large : ∀ i ∈ s, d ≤ drop i) (budget : ∑ i ∈ s, drop i ≤ c) :
    (s.card : ℝ)*d ≤ c := by
  have h := (Finset.sum_le_sum large).trans budget
  simpa using h

/-- One snapshot serves a short block if the tangent slopes vary little.
The centre is chosen from the left endpoint's q. -/
theorem block {i j k q p y e : ℝ} (h₁ : i ≤ k) (h₂ : k ≤ j)
    (centre : 2*q*y = i+j) (drift : |(q-p)*y| ≤ e) :
    |k-p*y| ≤ (j-i)/2 + e := by
  rw [abs_le] at drift ⊢
  constructor <;> linarith

/-- Exact minimax certificate for the affine control H = const - a² z. -/
theorem endpoint_lower {i j a y : ℝ} (hi : 0 < i) (hij : i ≤ j)
    (hy : 0 < y) :
    a*(j-i)^2/(2*(i+j)) ≤ max ((i-a*y)^2/y) ((j-a*y)^2/y) := by
  have hsum : 0 < 2*(i+j) := by linarith
  by_cases h : 2*a*y ≤ i+j
  · apply le_trans _ (le_max_right _ _)
    apply (div_le_div_iff₀ hsum hy).mpr
    have h1 : j-i ≤ 2*(j-a*y) := by linarith
    have h2 : (j-i)^2 ≤ 4*(j-a*y)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ j-i by linarith)
        (show 0 ≤ 2*(j-a*y)-(j-i) by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (j-i)),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ i+j by linarith)]
  · apply le_trans _ (le_max_left _ _)
    apply (div_le_div_iff₀ hsum hy).mpr
    have e : 2*(i+j)*(i-a*y)^2-a*(j-i)^2*y =
        (2*a*y-i-j)*((i+j)*a*y-2*i^2) := by ring
    have hh : (i+j)*a*y-2*i^2 ≥ 0 := by
      nlinarith [mul_nonneg (show 0 ≤ i+j by linarith)
        (show 0 ≤ 2*a*y-i-j by linarith),
        mul_nonneg (show 0 ≤ j-i by linarith) (show 0 ≤ j+3*i by linarith)]
    linarith [mul_nonneg (show 0 ≤ 2*a*y-i-j by linarith) hh]

theorem midpoint {i j a : ℝ} (hi : 0 < i) (hij : i ≤ j) (ha : 0 < a) :
    let y := (i+j)/(2*a)
    (i-a*y)^2/y = a*(j-i)^2/(2*(i+j)) ∧
    (j-a*y)^2/y = a*(j-i)^2/(2*(i+j)) := by
  have h : 0 < i+j := by linarith
  dsimp
  constructor <;> field_simp <;> ring

/-- Compare independent openings and one compulsory shared opening with
a shared schedule that serves every channel. h includes the reference cost. -/
theorem schedule_wins (N shots hits c h : ℝ) :
    (N - c*N < N - c*shots - h ∧ hits - c < N - c*shots - h) ↔
    (h < c*(N-shots) ∧ h + c*(shots-1) < N-hits) := by
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- A single reference provider pays h. b is the independent payoff and
d the savings per member, before charging h. -/
theorem private_conflict (b d h N : ℝ) (hN : 0 < N) :
    (b+d-h < b ∧ b < b+d-h/N) ↔ (d < h ∧ h < N*d) := by
  have e : h/N < d ↔ h < N*d := by rw [div_lt_iff₀ hN, mul_comm d N]
  rw [← e]
  constructor <;> rintro ⟨a, c⟩ <;> constructor <;> linarith

/-- One generation of competition. A fraction r of returns funds
reproduction in intact teams, the rest funds individual copies. -/
theorem provider_advantage (b d h N r f : ℝ) :
    r*(b+d-h/N) + (1-r)*(b+d-h) - (b+f*(d-h/N)) =
      (1-f)*(d-h/N) - (1-r)*(1-1/N)*h := by ring

theorem share_increases {mass provider mean : ℝ} (hm : 0 < mass) (hw : 0 < mean) :
    mass < mass*provider/mean ↔ mean < provider := by
  rw [lt_div_iff₀ hw, mul_lt_mul_iff_right₀ hm]

theorem example_threshold (r : ℝ) :
    (0 : ℝ) < (1-1/2)*(21/100-(1/2)/25) - (1-r)*(1-1/25)*(1/2) ↔
      77/96 < r := by
  constructor <;> intro h <;> linarith

end
end ShearOctave
