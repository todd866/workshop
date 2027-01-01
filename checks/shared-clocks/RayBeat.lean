import Mathlib

/-! RayBeat. Finite and algebraic steps of the continuous-time argument in
CLOCK_RAY_BEAT.md. The Fourier coefficient argument is on paper. -/
namespace RayBeat

theorem two_contacts (d : ℝ) :
    1-(1-d)^2 = 31/256 + (15/8)*(d-1/16) - (d-1/16)^2 := by ring

open MeasureTheory in
theorem advantage {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : Ω → ℝ) (hd : Integrable d μ)
    (hs : Integrable (fun x => (d x-1/16)^2) μ)
    (avg : (∫ x, d x ∂μ) = 1/16) :
    (∫ x, 1-(1-d x)^2 ∂μ) = 31/256 - ∫ x, (d x-1/16)^2 ∂μ := by
  have i : Integrable (fun x => (15/8)*(d x-1/16)) μ :=
    (hd.sub (integrable_const _)).const_mul _
  have j : Integrable (fun x => 31/256+(15/8)*(d x-1/16)) μ := (integrable_const _).add i
  simp_rw [two_contacts]
  rw [integral_sub j hs, integral_add (integrable_const (31/256 : ℝ)) i,
    integral_const_mul, integral_sub hd (integrable_const (1/16 : ℝ)), avg]
  simp

theorem once (d e : ℝ) :
    (1-(1-d)^2 + (1-(1-e)^2))/2 ≤ 1-(1-(d+e)/2)^2 := by
  nlinarith [sq_nonneg (d-e)]

/-- At a random instant four sign choices out of 64 yield a uniform board. -/
def same (a b c : Bool) : Bool := (a == b) && (b == c)
def signAt (n i : ℕ) := (n / 2^i % 2 == 1)
def opens (n : ℕ) := same (signAt n 0) (signAt n 1) (signAt n 2) &&
  same (signAt n 3) (signAt n 4) (signAt n 5)
theorem occupancy : ((List.range 64).filter opens).length = 4 := by decide +kernel

theorem factor (a b c : ℝ) (ha : a^2 = 1) (hb : b^2 = 1) (hc : c^2 = 1) :
    (1+a*b+a*c+b*c)^2 = 4*(1+a*b+a*c+b*c) := by
  linear_combination (b^2+c^2+2*b*c)*ha + (1+c^2+2*a*c)*hb + (2+2*a*b)*hc

/-- If sum and difference are integral, each doubled speed is integral. -/
theorem doubled (u v : ℝ) (a b : ℤ) (hs : u+v = a) (hd : u-v = b) :
    2*u = ((a+b : ℤ) : ℝ) ∧ 2*v = ((a-b : ℤ) : ℝ) := by
  push_cast
  constructor <;> linarith

theorem oddPair (a b : ℤ) (ha : a%2 = 1) (hb : b%2 = 1) :
    (-b)%2 = 1 ∧ a%2 = 1 ∧ a*(-b)+b*a = 0 := by
  exact ⟨by omega, ha, by ring⟩

theorem fourTie (a b c d : ℤ) (ha : a%2 = 1) (hb : b%2 = 1)
    (hc : c%2 = 0) (hd : d%2 = 0) :
    (-(b+c+d))%2 = 1 ∧ a%2 = 1 ∧ a*(-(b+c+d))+b*a+c*a+d*a = 0 := by
  exact ⟨by omega, ha, by ring⟩

theorem uniqueMinimum (a b c d i j k l : ℤ)
    (ha : a%2 = 1) (hb : b%2 = 0) (hc : c%2 = 0) (hd : d%2 = 0)
    (hi : i%2 = 1) : a*i+b*j+c*k+d*l ≠ 0 := by
  intro h
  have g1 : (a*i)%2 = 1 := by rw [Int.mul_emod, ha, hi]; norm_num
  have g2 : (b*j)%2 = 0 := by rw [Int.mul_emod, hb]; norm_num
  have g3 : (c*k)%2 = 0 := by rw [Int.mul_emod, hc]; norm_num
  have g4 : (d*l)%2 = 0 := by rw [Int.mul_emod, hd]; norm_num
  omega

theorem integral_cancel (f : ℝ → ℝ) (t : ℝ)
    (hp : Function.Periodic f 1) (hs : ∀ x, f (x+t) = -f x) :
    (∫ x in (0:ℝ)..1, f x) = 0 := by
  have h := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := 1) f t
  have p := hp.intervalIntegral_add_eq t 0
  rw [zero_add, add_comm (1:ℝ) t, p, zero_add] at h
  simp_rw [hs] at h
  rw [intervalIntegral.integral_neg] at h
  linarith

theorem floorEnergy (a r : ℕ) :
    4^a ≤ (2^a*(2*r+1))^2 := by
  rw [mul_pow, pow_right_comm]
  have h : 1 ≤ (2*r+1)^2 := by exact Nat.one_le_pow 2 _ (by omega)
  change 4^a ≤ 4^a * _
  exact Nat.le_mul_of_pos_right _ h

theorem rareCost (a r : ℕ) (ha : 2 ≤ a) (hr : 1 ≤ r) :
    4^a + 128 ≤ (2^a*(2*r+1))^2 := by
  rw [mul_pow, pow_right_comm]
  have h : 9 ≤ (2*r+1)^2 := by nlinarith
  have h' : 4^2 ≤ 4^a := Nat.pow_le_pow_right (by decide) ha
  change 4^a + 128 ≤ 4^a * _
  nlinarith

/-- The smaller two levels of each bank are disjoint. Order the banks by
their second level, keeping their highest levels free. -/
theorem fourLevels (a b d e : ℕ) (hab : a < b) (hde : d < e)
    (hbe : b < e) (had : a ≠ d) (hbd : b ≠ d) :
    3 ≤ e ∧ 85 ≤ 4^a + 4^b + 4^d + 4^e := by
  have h1 (i : ℕ) : 1 ≤ 4^i := Nat.one_le_pow i 4 (by decide)
  have h2 (i : ℕ) (h : 1 ≤ i) : 4^1 ≤ 4^i := Nat.pow_le_pow_right (by decide) h
  have h3 (i : ℕ) (h : 2 ≤ i) : 4^2 ≤ 4^i := Nat.pow_le_pow_right (by decide) h
  have he : 3 ≤ e := by omega
  have h4 : 4^3 ≤ 4^e := Nat.pow_le_pow_right (by decide) he
  refine ⟨he, ?_⟩
  by_cases h : d < a
  · have := h2 a (by omega)
    have := h3 b (by omega)
    have := h1 d
    omega
  by_cases g : d < b
  · have := h2 d (by omega)
    have := h3 b (by omega)
    have := h1 a
    omega
  · have := h2 b (by omega)
    have := h3 d (by omega)
    have := h1 a
    omega

theorem sixMoving (a b c d e f : ℕ) (hab : a < b) (hbc : b < c)
    (hde : d < e) (hef : e < f) (hbe : b < e) (had : a ≠ d) (hbd : b ≠ d) :
    357 ≤ 4^a+4^b+4^c+4^d+4^e+4^f := by
  obtain ⟨he,hs⟩ := fourLevels a b d e hab hde hbe had hbd
  have h : 4^2 ≤ 4^c := Nat.pow_le_pow_right (by decide) (by omega)
  have h' : 4^4 ≤ 4^f := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem extraLevel (a b c d e f : ℕ) (hab : a < b) (hbc : b < c)
    (hde : d < e) (hef : e < f) (hbe : b < e) (had : a ≠ d) (hbd : b ≠ d) :
    5 ≤ c ∨ 5 ≤ f ∨ (2 ≤ c ∧ (c = d ∨ c = e ∨ c = f)) := by omega

theorem costs :
    1^2+2^2+4^2+4^2+8^2+16^2 = (357 : ℕ) ∧
    1^2+2^2+4^2+12^2+8^2+16^2 = (485 : ℕ) ∧
    1^2+2^2+4^2+8^2 = (85 : ℕ) := by decide

/-- Four binary time digits in order from most to least significant.
    A quarter turn gives the XOR of adjacent digits. -/
def record (flip : Bool) (k : ℕ) : List Bool :=
  let a := signAt k 3
  let b := signAt k 2
  let c := signAt k 1
  let d := signAt k 0
  [a, b, c, a ^^ b, (b ^^ c) ^^ flip, c ^^ d]

def visits (flip : Bool) : Nat :=
  ((List.range 16).filter fun k =>
    let w := record flip k
    same w[0]! w[1]! w[2]! && same w[3]! w[4]! w[5]!).length

def uniformPairs (flip : Bool) : Bool :=
  (List.range 6).all fun i => (List.range i).all fun j =>
    [true, false].all fun x => [true, false].all fun y =>
      ((List.range 16).filter fun k =>
        let w := record flip k
        (w[i]! == x) && (w[j]! == y)).length == 4

theorem pairwise : uniformPairs false = true ∧ uniformPairs true = true := by
  decide +kernel

theorem access : visits false = 2 ∧ visits true = 0 := by decide +kernel

theorem relation (a b c flip : Bool) :
    (a ^^ c ^^ (a ^^ b) ^^ ((b ^^ c) ^^ flip)) = flip := by
  cases a <;> cases b <;> cases c <;> cases flip <;> decide

end RayBeat
