import Mathlib

/- See CLOCK_RAY_FARE.md for the port reduction, settlement assumptions,
   continuous dynamics, and finite-population controls. -/
namespace RayFare
noncomputable section
open Finset

def C : ℝ := 19/20
def top : ℝ := 43/36
def limit : ℝ := 171/215
def W (x d : ℝ) := 208/225 + 17/225*d - x/20
def gap (d : ℝ) := 27/100*(1-d)

theorem from_ports (x d e : ℝ) :
    ((8/9-7/18*d-x/10)+(24/25+27/50*e))/2 =
    W x d + gap d - gap e := by unfold W gap; ring

theorem homogeneous (x d : ℝ) (hd : d ≤ 1) (hx : d ≤ x) :
    W x d ≤ C ∧ (W x d = C ↔ x = 1 ∧ d = 1) := by
  unfold W C
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    norm_num

theorem receipt (x d : ℝ) (hd : 0 ≤ d) (hx : 0 ≤ x) :
    W x d + gap d ≤ top ∧ (W x d + gap d = top ↔ x = 0 ∧ d = 0) := by
  unfold W gap top
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    norm_num

theorem bounds (x d e : ℝ) (hx : x ≤ 2) (hd : d ≤ 1)
    (he : 0 ≤ e) : 0 < W x d + gap d - gap e := by
  unfold W gap
  linarith

theorem threshold (h j : ℝ) (hh : 0 ≤ h) :
    (1+(h+j)/2)/(1+h) ≤ limit ↔ 88+215*j ≤ 127*h := by
  unfold limit
  rw [div_le_iff₀ (by linarith : 0 < 1+h)]
  constructor <;> intro eq <;> linarith

theorem solo_margin (r u : ℝ) (hr : 0 ≤ r) (hl : r ≤ limit)
    (hu : u ≤ top) : 0 ≤ C-r*u := by
  have h := mul_le_mul_of_nonneg_left hu hr
  unfold limit at hl
  unfold top at h
  unfold C
  linarith

theorem solo_strict (r u : ℝ) (hr : 0 ≤ r) (hl : r < limit)
    (hu : u ≤ top) : 0 < C-r*u := by
  have h := mul_le_mul_of_nonneg_left hu hr
  unfold limit at hl
  unfold top at h
  unfold C
  linarith

def term (p a h r w g b s y : ℝ) :=
    a*(C-w)*y + (1-r)*s*a*b - r*s*b*(p*g-h)

theorem expansion (p a h r w g b s y : ℝ) (ha : h = C*p-a) :
    C*(w+g)*term p a h r w g b s y =
    (1-s)*C*(w+g)*a*(C-w)*y +
    s*(C*a*(C-w)*((w+g)*y-b) + (C+g)*a*(C-r*(w+g))*b +
       r*(w+g)*b*(C-g)*h) := by
  rw [ha]
  unfold term
  ring

theorem term_lower (p a h r w g b s y : ℝ) (ha : h = C*p-a)
    (hh : 0 ≤ h) (hr : 0 ≤ r) (hw : w ≤ C) (hgc : g ≤ C)
    (hs : 0 ≤ s) (hb : 0 ≤ b) (hu : 0 < w+g)
    (ha' : 0 ≤ a) (hby : b ≤ (w+g)*y) :
    (1-s)*C*(w+g)*a*(C-w)*y + s*((C+g)*a*(C-r*(w+g))*b)
      ≤ C*(w+g)*term p a h r w g b s y := by
  rw [expansion p a h r w g b s y ha]
  have hc : 0 < C := by unfold C; norm_num
  have hn := sub_nonneg.mpr hw
  have hm := sub_nonneg.mpr hgc
  have hk := sub_nonneg.mpr hby
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hs
  exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))

theorem term_pos (p a h r w g b s y : ℝ) (ha : h = C*p-a)
    (hh : 0 ≤ h) (hr : 0 ≤ r) (hw : w ≤ C) (hg : 0 ≤ g) (hgc : g ≤ C)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hb : 0 < b) (hu : 0 < w+g)
    (ha' : 0 < a) (hy : 0 < y) (hby : b ≤ (w+g)*y)
    (hm : 0 < C-r*(w+g)) (diff : w < C ∨ 0 < s) :
    0 < term p a h r w g b s y := by
  have hc : 0 < C := by unfold C; norm_num
  have hl := term_lower p a h r w g b s y ha hh hr hw hgc hs hb.le hu ha'.le hby
  have hpos : 0 < C*(w+g)*term p a h r w g b s y := by
    apply lt_of_lt_of_le _ hl
    have h1 := sub_nonneg.mpr hs'
    have h2 := sub_nonneg.mpr hw
    by_cases h0 : 0 < s
    · positivity
    · have he : s = 0 := by linarith
      have h3 := sub_pos.mpr (diff.resolve_right h0)
      rw [he]
      positivity
  exact pos_of_mul_pos_right hpos (by positivity)

/-- Sum the contributions from arbitrary finite competing policies. -/
theorem summed {ι : Type*} (m : Finset ι) (p a h r : ℝ)
    (w g b s y : ι → ℝ) :
    ∑ i ∈ m, term p a h r (w i) (g i) (b i) (s i) (y i) =
      a*(∑ i ∈ m, ((C-w i)*y i + (1-r)*s i*b i))
      + h*(∑ i ∈ m, r*s i*b i) - p*(∑ i ∈ m, g i*(r*s i*b i)) := by
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold term
  ring

theorem activity (a p t h solos g rateP rateH : ℝ)
    (ha : a = C*p - h) (hp : rateP = a - t*p)
    (hh : rateH = p*g - (t+solos)*h) :
    C*rateP-rateH = a*(C-t)+h*solos-p*g := by
  rw [hp, hh, ha]
  ring

theorem aggregate {ι : Type*} (m : Finset ι) (p a r : ℝ)
    (w b s y : ι → ℝ)
    (hA : a+(∑ i ∈ m, b i) = C*p+∑ i ∈ m, w i*y i)
    (hP : p+(∑ i ∈ m, y i) = 1) :
    C-(a+∑ i ∈ m, (1-s i+r*s i)*b i) =
      ∑ i ∈ m, ((C-w i)*y i+(1-r)*s i*b i) := by
  have h : (∑ i ∈ m, (1-s i+r*s i)*b i) +
      (∑ i ∈ m, ((C-w i)*y i+(1-r)*s i*b i)) =
      (∑ i ∈ m, b i) + C*(∑ i ∈ m, y i) - ∑ i ∈ m, w i*y i := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  linear_combination -h - hA - C*hP

theorem strict_sum {ι : Type*} (m : Finset ι) (p a h r : ℝ)
    (w g b s y : ι → ℝ) (ha : h = C*p-a) (ha' : 0 < a) (hh : 0 ≤ h)
    (hr : 0 ≤ r) (hl : r < limit) (hne : m.Nonempty)
    (rows : ∀ i ∈ m, w i ≤ C ∧ 0 ≤ g i ∧ g i ≤ C ∧ 0 ≤ s i ∧ s i ≤ 1 ∧
      0 < b i ∧ 0 < w i+g i ∧ w i+g i ≤ top ∧ 0 < y i ∧
      b i ≤ (w i+g i)*y i ∧ (w i < C ∨ 0 < s i)) :
    0 < ∑ i ∈ m, term p a h r (w i) (g i) (b i) (s i) (y i) := by
  refine sum_pos (fun i hi => ?_) hne
  obtain ⟨hw,hg,hgc,hs,hs',hb,hu,ht,hy,hby,diff⟩ := rows i hi
  exact term_pos _ _ _ _ _ _ _ _ _ ha hh hr hw hg hgc hs hs' hb hu ha' hy hby
    (solo_strict r _ hr hl ht) diff

theorem solo_attack (r : ℝ) :
    0 < r*top-C ↔ limit < r := by
  unfold top C limit
  constructor <;> intro h <;> linarith

theorem invasion_bound (r p b m t s : ℝ) (hr : 0 ≤ r) (hp : 0 ≤ p)
    (h : top*m ≤ b) :
    (r*top*p-(t+s))*m ≤ r*b*p-(t+s)*m := by
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hr) hp]

theorem witness (p m : ℝ) (hp : p = 679/704) (hm : m = p*(1-p)/(2-p)) :
    let a := C*p-27/100*m
    let b := 208/225*(1-p)+27/100*m
    let solo := 4/5*b
    a-(a+solo)*p = 0 ∧ solo*p-(a+2*solo)*m = 0 := by
  rw [hm, hp]
  norm_num [C]

theorem pairing_first (r p : ℝ) (hr : r < 1) (hp : 0 < p) (hp' : p < 1) :
    0 < (208/225)*p*(1-p)*(1-r) := by
  have h₁ := sub_pos.mpr hp'
  have h₂ := sub_pos.mpr hr
  positivity

theorem mixed_start (p : ℝ) :
    let m := p*(1-p)
    let a := C*p-27/100*m
    let b := 208/225*(1-p)+27/100*m
    a-(a+3/4*b)*p = p*(1-p)*(27/400*p-1/75) := by
  dsimp [C]
  ring

theorem equal_delivery (p m : ℝ) :
    let a := C*p-27/100*m
    let b := 208/225*(1-p)+27/100*m
    a-(a+b)*p = (23/900)*p*(1-p)-27/100*m := by
  dsimp [C]
  ring

end
end RayFare
