import Mathlib

/- Scalar and two-type proofs for CLOCK_RAY_PAIR.md. The oscillator limit,
   Laplace transform and growth argument are proved in the note. -/
namespace RayPair
noncomputable section

def mean (h l : ℝ) : ℝ := (h+l)/2
def same (r : ℝ) : ℝ := (1+r)/2
def flip (r : ℝ) : ℝ := (1-r)/2
def detAt (x h l r : ℝ) : ℝ :=
  (x - same r*h)*(x - same r*l) - flip r*l*(flip r*h)
def slope (x h l : ℝ) : ℝ := x*mean h l - h*l
def crit (x h l : ℝ) : ℝ := x*(x-mean h l)/slope x h l

theorem orientationGain (a b p q g : ℝ) :
    g*(a*p + b*q)^2 - g*(a*p - b*q)^2 = 4*g*a*b*p*q := by ring

theorem unbiased (r : ℝ) : same r + flip r = 1 ∧ same r - flip r = r := by
  unfold same flip
  constructor <;> ring

theorem noSingleSignEffect (h l : ℝ) : (h+l)/2 = (l+h)/2 := by ring

theorem copyEquation (p h l r : ℝ) :
    same r*h*p + flip r*l*(1-p) - p*(h*p+l*(1-p)) =
      p*(1-p)*(h-l) + flip r*(l*(1-p)-h*p) := by
  unfold same flip
  ring

theorem composition (x h l r : ℝ) :
    detAt x h l r = x*(x-mean h l) - r*slope x h l := by
  unfold detAt same flip slope mean
  ring

theorem slopePos (x h l : ℝ) (hm : mean h l < x) (hp : 0 < mean h l) :
    0 < slope x h l := by
  have ht := mul_pos (sub_pos.mpr hm) hp
  unfold slope mean at *
  nlinarith [sq_nonneg (h-l)]

theorem criticalTest (x h l r : ℝ) (hs : 0 < slope x h l) :
    detAt x h l r < 0 ↔ crit x h l < r := by
  rw [composition, crit, div_lt_iff₀ hs, sub_neg]

theorem criticalRange (x h l : ℝ) (hl : l < x) (hx : x < h)
    (hm : mean h l < x) (hp : 0 < mean h l) :
    0 < crit x h l ∧ crit x h l < 1 := by
  have hs := slopePos x h l hm hp
  constructor
  · exact div_pos (mul_pos (lt_trans hp hm) (sub_pos.mpr hm)) hs
  · rw [← criticalTest x h l 1 hs]
    unfold detAt same flip
    linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hx) (sub_pos.mpr hl)]

theorem eigenTest (x h l r lo hi : ℝ)
    (add : lo+hi = (1+r)*mean h l) (mul : lo*hi = r*h*l)
    (order : lo ≤ hi) (hr : r ≤ 1) (hp : 0 ≤ mean h l)
    (hm : mean h l < x) (hs : 0 < slope x h l) :
    x < hi ↔ crit x h l < r := by
  have ha : lo < x := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) hp]
  have hf : detAt x h l r = (x-lo)*(x-hi) := by
    rw [composition]
    unfold slope
    linarith only [mul, congrArg (fun z => x*z) add]
  rw [← criticalTest x h l r hs, hf]
  constructor
  · exact fun hlt => mul_neg_of_pos_of_neg (sub_pos.mpr ha) (sub_neg.mpr hlt)
  · intro hneg
    by_contra! bad
    exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr bad))) hneg

theorem delayBound (a b w p q r k : ℝ)
    (h : 0 ≤ 2*r-a-b) (hk : k ≤ p)
    (hg : 2*w ≤ 2*r*k) :
    a*(p-k)+b*(q-k)+2*w ≤ b*(q-p)+2*r*p := by
  linarith [mul_nonneg h (sub_nonneg.mpr hk)]

theorem cheapFrontier (i h l r : ℝ) (hi : 0.479 < i)
    (hh : h ≤ 0.459) (hl : l ≤ 0.459)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < x+y) :
    (same r*h*x + flip r*l*y) + (flip r*h*x + same r*l*y) < i*(x+y) := by
  have h1 := mul_le_mul_of_nonneg_right hh hx
  have h2 := mul_le_mul_of_nonneg_right hl hy
  unfold same flip
  linarith [mul_pos (sub_pos.mpr hi) ht]

theorem fastCeiling (u v r : ℝ) (hu : u = 929/1050) (hv : v = 257/275)
    (hr : r ≤ 4184/10000) :
    (11/36)*(v^6-u^6)+2*r*u^6 < (459/1000 : ℝ) := by
  rw [hu,hv]
  linarith

theorem largeDiscount (a b u v x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ≤ u) (hy : y ≤ v) :
    a*x + b*y ≤ a*u + b*v := by
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

theorem witness (d h l r : ℝ) (hd : same r*h < d) (hr : r < 1) (hl : 0 < l)
    (hdet : detAt d h l r < 0) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
      same r*h*x + flip r*l*y = d*x ∧ flip r*h*x + same r*l*y > d*y := by
  refine ⟨flip r*l, d-same r*h, mul_pos ?_ hl, sub_pos.mpr hd, ?_, ?_⟩
  · unfold flip
    linarith
  · ring
  · unfold detAt at hdet
    linarith

/-- Equal weights within each reflected pair leave the first sign unbiased
    after arbitrary, possibly very unequal, output by the two classes. -/
theorem signMarginal (good bad h l : ℝ) :
    h*(good/2)+l*(bad/2) = (h*good+l*bad)/2 := by ring

theorem selectionFromBalance (h l r : ℝ) (hr : 0 < r) (hh : l < h) :
    (h+l)/4 < same r*h/2 + flip r*l/2 := by
  unfold same flip
  linarith [mul_pos hr (sub_pos.mpr hh)]

theorem timeWeight (u k w z : ℝ) (hz : 0 < 1+z) :
    (1+z) * (u*(k+2*w/(1+z))) = u*((1+z)*k+2*w) := by
  field_simp

end
end RayPair
