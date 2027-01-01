import Mathlib

/- Scalar certificates for CLOCK_RAY_CATCH.md. The spectral analysis,
   scattering, integrals and asymptotic statements are written arguments. -/
namespace RayCatch
noncomputable section

theorem lowRatio (r s : ℝ) (hr : 0 ≤ r) (hs : 1/5 ≤ s)
    (hh : s^2 = 1/25+r^2) (hg : r ≤ 3/20) :
    0 ≤ r/(1/5+s) ∧ r/(1/5+s) ≤ 1/3 := by
  have h : 0 < 1/5+s := by linarith
  refine ⟨div_nonneg hr h.le, (div_le_iff₀ h).mpr ?_⟩
  by_cases t : 3*r ≤ 1/5
  · linarith
  nlinarith

theorem lowShift (g s : ℝ) (hg : 0 ≤ g) (hu : g ≤ 3/20)
    (hs : 1/5 ≤ s) (h : s^2 = 1/25+g^2) :
    1/2 ≤ 7/10+g-s ∧ 7/10+g-s ≤ 3/5 := by constructor <;> nlinarith

theorem highShift (g s : ℝ) (hg : 0 ≤ g) (hu : g ≤ 3/20)
    (hs : 1/5 ≤ s) (h : s^2 = 1/25+g^2) :
    7/10+g+s ≤ 11/10 ∧ (1 < 7/10+g+s ↔ 1/12 < g) := by
  constructor
  · nlinarith
  constructor <;> intro H <;> nlinarith

theorem modeTail (a r : ℝ) (h : 1 < a) (hr : r = -1/a) :
    |r| < 1 ∧ 3+a-r = 3-r-1/r := by
  have ha : 0 < a := by linarith
  rw [hr]
  constructor
  · rw [abs_div, abs_neg, abs_one, abs_of_pos ha]
    exact (div_lt_one ha).mpr h
  · field_simp
    ring

theorem modeFrequency (a : ℝ) (hl : 1 < a) (hu : a ≤ 11/10) :
    5 < 3+a+1/a ∧ 3+a+1/a ≤ (9/4)^2 := by
  have hp : 0 < a := by linarith
  constructor
  · field_simp
    nlinarith [sq_pos_of_pos (sub_pos.mpr hl)]
  · field_simp
    nlinarith

theorem bridgeFactor (g s : ℝ) (hh : s^2 = 1/25+g^2) :
    (7/10+g+s-1)*(1-(7/10+g-s)) = 3/5*(g-1/12) := by
  nlinarith

theorem gapMass (p m : ℝ) (hp : 1/5 ≤ p) (hm : 3/40 ≤ m) :
    3/200 ≤ p*m := by nlinarith

theorem sincMargin (s : ℝ) (hl : 15/16 ≤ s) (hu : s ≤ 10/9) :
    1-s^2/6+s^4/120 < 9/10 := by
  nlinarith [mul_le_mul_of_nonneg_left
    (show s^2 ≤ (10/9)^2 by nlinarith) (sq_nonneg s)]

theorem windowBound (M d : ℝ) (h : M ≤ d+M/2) : M ≤ 2*d := by linarith

theorem smallPartner (t d : ℝ) (ht : t ≤ 1/3) (hd : 0 ≤ d) (hu : d ≤ 1/196) :
    t*(1+d)+d < 1 := by nlinarith

theorem shortContact (t d : ℝ) (hd : 0 ≤ d) (hc : 1 < (1+d)*(1-t^2)+d) :
    t^2 < 2*d := by nlinarith [mul_nonneg hd (sq_nonneg t)]

theorem correction (e M : ℝ) (hm : M ≤ 2*e^2) :
    M*(4*e)^2/2 ≤ 16*e^4 := by
  nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg e)]

theorem centralContact (t d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1/196)
    (ht : t^2 ≤ d/4) :
    9/20*d ≤ (1+d)*(1-9/5*t^2)-16*d^2-1 := by
  nlinarith [mul_le_mul_of_nonneg_left ht hd]

theorem noReturn (e : ℝ) (he : 0 ≤ e) (hu : e ≤ 1/14) :
    (1+e^2)*(1-3/200)+8*e^3 < 1 := by
  nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg e)]

theorem angularMargin (e w t : ℝ) (he : 0 ≤ e) (hu : e ≤ 1/14)
    (hw : 0 ≤ w) (hb : w ≤ 9/4) (ht : |t| ≤ 2*e) :
    9/10 ≤ 1-(w*t)^2/2 := by
  have h : |w*t| ≤ 9/28 := by
    rw [abs_mul, abs_of_nonneg hw]
    nlinarith [mul_le_mul_of_nonneg_left ht hw]
  rw [abs_le] at h
  nlinarith

theorem captured (e w R I : ℝ) (he : 0 ≤ e) (hw : 0 < w)
    (hr : 9/10*(9/20*e^2)*e ≤ R) (hi : R^2+I^2 ≤ (8*e^3)^2) :
    2/25*w*e^6 ≤ w*(R^2+I^2)/2 ∧ w*(R^2+I^2)/2 ≤ 32*w*e^6 := by
  have a : 2/5*e^3 ≤ R := by nlinarith [show 0 ≤ e^3 by positivity]
  have b : (2/5*e^3)^2 ≤ R^2 := pow_le_pow_left₀ (by positivity) a 2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left b hw.le, mul_nonneg hw.le (sq_nonneg I)]
  · nlinarith [mul_le_mul_of_nonneg_left hi hw.le]

theorem thresholdConstants :
    (1-(11/10:ℝ)⁻¹^2)/10 = 21/1210 ∧
    (3/5:ℝ)/(1-17/30)*2/26 = 18/169 ∧
    (16:ℝ)/(9*(3+17/30))*(18/169) = 960/18083 := by norm_num

theorem pulseArea (r a : ℝ) (h : a*r^2 = 2) :
    2*(r-a*r^3/6) = 4*r/3 := by linear_combination -r/3*h

theorem onset (a r w : ℝ) (h : a*r^2 = 2) :
    a*(w/2*(4*r/3)^2) = 16*w/9 := by linear_combination 8*w/9*h

theorem aboveBand (a : ℝ) (ha : 1 < a) :
    (3+a+1/a-5)*a = (a-1)^2 := by
  field_simp
  ring

theorem endShares :
    (1:ℝ)/10 * (1 - 1/(11/10)^2) = 21/1210 ∧
    (1:ℝ)/2*((1+1/9)*(3+3/5)) = 2 ∧
    (16:ℝ)/(9*(3+3/5))*(21/1210) = 56/6534 := by norm_num

theorem handover (r A B : ℝ) (h : A = -r*B) :
    A^2 = r^2*B^2 := by rw [h]; ring

theorem reversalOfShares (a b x y : ℝ) (h : b = a/3) (k : y = -3*x) :
    a^2 = 9*b^2 ∧ y^2 = 9*x^2 := by rw [h,k]; constructor <;> ring

theorem excessEnergy (e d : ℝ) :
    e*(1+d)^2-e = e*d*(2+d) := by ring

open Finset

theorem concentration {ι : Type} (I : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hs : ∑ i ∈ I, p i = 1) :
    ∑ i ∈ I, (p i)^3 ≤ 1 := by
  refine le_trans (b := ∑ i ∈ I, p i) ?_ hs.le
  apply Finset.sum_le_sum
  intro i hi
  have h0 := hp i hi
  have h1 : p i ≤ 1 := (Finset.single_le_sum hp hi).trans_eq hs
  nlinarith [mul_le_mul_of_nonneg_right (show p i ^ 2 ≤ 1 by nlinarith) h0]

theorem uniformShare (n : ℝ) (hn : 0 < n) :
    n*(1/n)^3 = 1/n^2 := by field_simp

theorem concentrationFloor {ι : Type} (I : Finset ι) (p : ι → ℝ)
    (n : ℝ) (hn : 0 < n) (hc : (I.card : ℝ) = n)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hs : ∑ i ∈ I, p i = 1) :
    1/n^2 ≤ ∑ i ∈ I, (p i)^3 := by
  have h : ∀ i ∈ I, (3/n^2)*p i-2/n^3 ≤ p i^3 := by
    intro i hi
    have h0 := hp i hi
    have eq : p i^3-((3/n^2)*p i-2/n^3) = (p i-1/n)^2*(p i+2/n) := by
      field_simp
      ring
    exact sub_nonneg.mp (eq.symm ▸ (by positivity : 0 ≤ (p i-1/n)^2*(p i+2/n)))
  have q := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs, Finset.sum_const, nsmul_eq_mul, hc] at q
  refine le_trans (le_of_eq ?_) q
  field_simp
  ring

end
end RayCatch
