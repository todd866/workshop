import Mathlib

/-! Consequences of the explicitly bounded probabilities in KIT_DUEL.md.
The construction of the transition matrix and its interval evaluation are external. -/
namespace KitDuel
open Finset
noncomputable section

theorem force_span {m j : ℕ} (hm : m ≤ 7) (hcap : j ≤ 2*m) (h : 13 ≤ j) :
    m = 7 := by omega

/-- A complete thirteenth transfer in the balanced loop. -/
theorem six_double {singles doubles : ℕ} (h : singles+doubles=7)
    (q : singles+2*doubles=13) : singles=1 ∧ doubles=6 := by omega

/-- A uniform packet in a winner with d specialists. -/
theorem within_sign {d miss : ℝ} :
    (2*d-miss)/13 - d/7 = (d-7*miss)/91 := by ring

/-- For a contest between two groups the sum is the newborn frequency
minus the mean of the two founder frequencies. -/
theorem price_pair (a b x y w : ℝ) :
    w*x + (1-w)*y - (a+b)/2 =
      (w-1/2)*(a-b) + w*(x-a) + (1-w)*(y-b) := by ring

/-- Two disjoint certified outcomes. -/
theorem residual {a b x y : ℝ} (ha : a ≤ x) (hb : b ≤ y)
    (hs : x+y=1) : 0 ≤ x-a ∧ x-a ≤ 1-a-b := by constructor <;> linarith

/-- Difference of expected observables in the winner, one bounded signed
contribution per side. Party probability errors are bounded by packet errors. -/
theorem within_error {x y u v a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |x+y - a*u - b*v| ≤ max (x+y) (u+v) := by
  rw [abs_le]
  constructor
  · nlinarith [le_max_right (x+y) (u+v), mul_le_mul_of_nonneg_right ha.2 hu,
      mul_le_mul_of_nonneg_right hb.2 hv]
  · nlinarith [le_max_left (x+y) (u+v), mul_nonneg ha.1 hu, mul_nonneg hb.1 hv]

/-- A cylinder probability lower bound survives L gated opportunities. -/
theorem gate_factor {ε : ℝ} (he : ε ∈ Set.Icc (0:ℝ) 1) (L : ℕ) :
    1-(L:ℝ)*ε ≤ (1-ε)^L := by
  induction L with
  | zero => simp
  | succ l ih =>
    rw [pow_succ]
    push_cast
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr he.2)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (sq_nonneg ε)]

def quad (a b c r : ℝ) : ℝ := (1-r)^2*a + 2*r*(1-r)*b + r^2*c

theorem recover_mid (a b c : ℝ) : 2*quad a b c (1/2) - (a+c)/2 = b := by
  unfold quad
  ring

theorem quad_pos {a b c r : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hr' : r < 1) : 0 < quad a b c r := by
  have : 0 < 1-r := by linarith
  unfold quad
  positivity

theorem quad_down {a b c x y : ℝ} (hab : b < a) (hbc : c < b)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) : quad a b c y < quad a b c x := by
  have e : quad a b c x - quad a b c y =
      (y-x)*((2-x-y)*(a-b)+(x+y)*(b-c)) := by unfold quad; ring
  rw [← sub_pos, e]
  have h : 0 < 2-x-y := by linarith
  have i : 0 < x+y := by linarith
  exact mul_pos (sub_pos.mpr hxy)
    (add_pos (mul_pos h (sub_pos.mpr hab)) (mul_pos i (sub_pos.mpr hbc)))

/-- A positive lower bound passes from normalized coefficients to the
whole interval. The finite verifier supplies the coefficient bounds. -/
theorem weighted_bound (s : Finset ℕ) (x w : ℕ → ℝ) (a : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hx : ∀ i ∈ s, a ≤ x i) : a ≤ ∑ i ∈ s, w i * x i := by
  calc
    a = ∑ i ∈ s, w i * a := by rw [← sum_mul, hs, one_mul]
    _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi) (hw i hi)

theorem conflict {p next inside between g : ℝ}
    (hp : 0 < p) (hq : p < 1) (hw : 0 < inside)
    (hd : next - p = between + inside)
    (hm : next - p = p*(1-p)*g) (hg : g < 0) :
    next < p ∧ between < -inside ∧ -inside < 0 := by
  have h := mul_neg_of_pos_of_neg (mul_pos hp (sub_pos.mpr hq)) hg
  exact ⟨by linarith, by linarith, neg_neg_of_pos hw⟩

/-- Exact invasion threshold for an isolated specialist versus a clone. -/
theorem critical {mixed clone r : ℝ} (hm : 0 < mixed) (hc : clone < 0) :
    0 < (1-r)*mixed + r*clone ↔ r < mixed/(mixed-clone) := by
  rw [lt_div_iff₀ (by linarith : 0 < mixed-clone)]
  constructor <;> intro h <;> linarith

theorem no_overshoot {F : ℝ → ℝ} {x p : ℝ} (h : StrictMonoOn F (Set.Icc 0 1))
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (fix : F p = p) (hlt : x < p) (grow : x < F x) : x < F x ∧ F x < p :=
  ⟨grow, (h hx hp hlt).trans_eq fix⟩

/-- In the fixed-ring control the same upward and downward proposals
preserve order, with each process absorbed when the resource is filled. -/
def move (k x : ℕ) (up : Bool) : ℕ :=
  if k ≤ x then k else if up then x+1 else x-1

theorem ring_order {x y k : ℕ} (h : x ≤ y) (up : Bool) :
    move k x up ≤ move k y up := by
  unfold move
  cases up <;> simp <;> split_ifs <;> omega

theorem extra_forward {x y k : ℕ} (h : x ≤ y) (hy : y ≤ k) :
    x ≤ move k y true := by unfold move; simp only [ite_true]; split <;> omega

end
end KitDuel
