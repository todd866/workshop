import Mathlib

/-! RayPort. Algebra and finite certificates for CLOCK_RAY_PORT.md. -/
namespace RayPort

def hits (a b c : ℕ) : ℕ :=
  (if a = b+1 then 1 else 0) + (if a = c+2 then 1 else 0) +
  (if b+1 = c+2 then 1 else 0)

def swaps (a b c : ℕ) := (hits b a c, hits c b a, hits a c b)

theorem one_step :
    swaps 0 1 2 = (1,3,1) ∧ swaps 1 2 0 = (3,1,1) ∧
    swaps 2 0 1 = (1,1,3) := by decide

theorem pilot_projection (a b c ab ac bc : ℝ)
    (ha : a = 1) (hb : b = 1) (hc : c = 1) :
    (a+b+c)/2 - (a+b+c+2*(ab+ac+bc))/6 = 1-(ab+ac+bc)/3 := by
  rw [ha,hb,hc]
  ring

theorem overlap (x y : ℝ) (hx : 9 ≤ |x|) (hy : |y| ≤ 1) :
    0 ≤ (y/x)^2 ∧ (y/x)^2 ≤ 1/81 := by
  have h : 81 ≤ x^2 := by nlinarith [sq_abs x]
  have g : y^2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
  refine ⟨sq_nonneg _, ?_⟩
  rw [div_pow, div_le_iff₀ (by linarith : 0 < x^2)]
  linarith

/-- Eighteen unordered pairs, with the sum over both orders absorbed. -/
theorem envelope (w c q e : ℝ) (hw : w = 6 - (c+q)/3+e)
    (hq : 0 ≤ q) (hq' : q ≤ 18/81) (he : |e| ≤ 3/100) :
    6 - c/3 - 2/27 - 3/100 ≤ w ∧ w ≤ 6 - c/3 + 3/100 := by
  obtain ⟨h1,h2⟩ := abs_le.mp he
  constructor <;> linarith

def band (p b : ℝ) := p + 575/100 ≤ b ∧ b ≤ p + 588/100
noncomputable def supply (a : ℝ) := (a/31)^2

theorem examples :
    band (supply 184) (4105/100) ∧ band (supply 185) (4145/100) ∧
    band (supply 186) (4185/100) := by norm_num [band,supply]

theorem separated :
    38/100 < supply 185 - supply 184 ∧ 38/100 < supply 186 - supply 185 := by
  norm_num [supply]

theorem release (p b w c : ℝ) (hb : band p b)
    (hc : c = 0 ∨ 1 ≤ c) (hl : 6 - c/3 - 2/27 - 3/100 ≤ w)
    (hh : w ≤ 6 - c/3 + 3/100) : b ≤ p+w ↔ c = 0 := by
  unfold band at hb
  rcases hc with h|h
  · exact iff_of_true (by linarith) h
  · exact iff_of_false (by linarith) (by linarith)

theorem silent (p b w q : ℝ) (hb : band p b) (hq : q ≤ p - 38/100)
    (hw : w ≤ 6 + 3/100) : q+w < b := by
  unfold band at hb
  linarith

theorem premature (p b w q : ℝ) (hb : band p b) (hq : p + 38/100 ≤ q)
    (hw : 6 - 1/3 - 2/27 - 3/100 ≤ w) : b ≤ q+w := by
  unfold band at hb
  linarith

theorem same_energy (x y z : ℝ) : x^2+y^2+z^2 = z^2+x^2+y^2 := by ring

/-- Counts scaled by 600^n. Slots 1 through 6 are surviving excursions.
Slot 0 holds the cumulative success mass with no further attrition. -/
def mass : ℕ → List ℕ
  | 0 => [0,0,0,0,0,0,0]
  | n+1 =>
    match mass n with
    | [r,a,b,c,d,e,f] =>
      [600*r+99*a,99*(2*b + (if n = 0 then 6 else 0)),99*(5*a+3*c),
       99*(4*b+4*d),99*(3*c+5*e),99*(2*d+6*f),99*e]
    | _ => []

def returned (n : ℕ) := (mass n).headD 0

/-- Twice the usable bid energy, with 31^2 denominators cleared. -/
def score (a k : ℕ) := 2*(14560*31 - 64*31^2 - 3*k) - a^2
def pot : ℕ := 14560*31

theorem extrema :
    score 186 6 ≤ score 185 7 ∧ score 185 7 ≤ score 184 7 ∧
    score 184 1 > score 185 1 := by decide

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem earliest :
    returned 116 * score 184 0 < 600^116 * pot ∧
    600^118 * pot < returned 118 * score 184 7 := by decide +kernel

theorem too_short :
    returned 118 * score 185 0 < 600^118 * pot := by decide +kernel

theorem enough :
    600^120 * pot < returned 120 * score 186 6 := by decide +kernel

theorem robust :
    100 * 600^160 * pot < 98 * returned 160 * score 186 6 := by decide +kernel

theorem control (r : ℝ) (hr : r ≤ 1/3) : 2*r < 1 := by linarith

theorem finiteInputs :
    62379 * 600^160 < 100000 * returned 160 ∧
    80886 * (100 * (2 * pot)) < 100000 * 98 * score 186 6 := by decide +kernel

theorem finiteStep :
    let f : ℚ := 62379/100000
    let h : ℚ := 80886/100000
    let z : ℚ := 978/1000
    (1-f) + f*(1-h+h*z)^2 < z := by norm_num

theorem noEarlyTriple (p q b w : ℝ) (hb : band p b) (hq : q ≤ p + 39/100)
    (hw : w ≤ 5 + 3/100) : q+w < b := by
  unfold band at hb
  linarith

end RayPort
