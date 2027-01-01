import Mathlib

/- CLOCK_RAY_GAIN.md derives the contact law, limiting averages and the
   stochastic dynamics on paper. These are deterministic steps within it. -/
namespace RayGain
noncomputable section
open Finset

theorem empty (x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 1) (h : 0 ≤ x) :
    x*y ≤ 1 := by nlinarith

theorem wrongSign (b x : ℝ) (hb : b ≤ 1/10000) (hx : x ≤ 1-3/4000) :
    x+b < 1 := by linarith

theorem firstGate (b x p : ℝ) (h : 1 ≤ x+b)
    (hx : x ≤ (3+p)/4) : 1-p ≤ 4*b := by linarith

theorem lag (b t a x : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1) (ht : t^2 ≤ 1)
    (hx : x ≤ a*(1-t^2)) (h : 1-x ≤ 4*b) :
    1-a ≤ 4*b ∧ t^2 ≤ 4*b := by
  constructor
  · nlinarith [mul_nonneg ha (sq_nonneg t)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ht)]

theorem forceUpper (b m : ℝ) (h : m ≤ b+m/2) : m ≤ 2*b := by linarith

theorem release (b : ℝ) (hb : b ≤ 1/10000) :
    1-3/200+b+2*b < 1 ∧ 1/3+3*b+2*b < 1 := by constructor <;> linarith

theorem packetExpansion (b u a v : ℝ) :
    (1-b*u)*(1-b*a*v^2) = 1-b*(u+a*v^2)+b^2*u*a*v^2 := by ring

theorem completeCap (H a z w t : ℝ) (ha : a ≠ 0) :
    H-a*t^2-z*w*t = H+z^2*w^2/(4*a)-a*(t+z*w/(2*a))^2 := by
  field_simp
  ring

theorem projection (u v C S w : ℝ) :
    (u+w*S)^2+(v-w*C)^2-(u^2+v^2) =
      2*w*(u*S-v*C)+w^2*(C^2+S^2) := by ring

theorem relative (c s z k h : ℝ) (hp : c^2+s^2 = 1) :
    c^2+(-s-z*k*h)^2 = 1+2*z*k*s*h+z^2*k^2*h^2 := by
  linear_combination hp

theorem paired (s h q k : ℝ) :
    let f := fun v : ℝ => -q/2*(2*k*v*h+k^2*h^2) + q*(q+2)/8*(2*k*v*h)^2
    (f s+f (-s))/2 = k^2*h^2*(-q/2 + q*(q+2)/2*s^2) := by
  dsimp
  ring

theorem phaseMoment (r I J : ℝ) (hr : 0 < r)
    (h : I-J = (r+3)*J) : J = I/(r+4) := by
  apply (eq_div_iff (by linarith : r+4 ≠ 0)).mpr
  linarith

theorem coefficient (r q : ℝ) (hr : 0 < r) :
    -q/2 + q*(q+2)/2/(r+4) = q*(q-r-2)/(2*(r+4)) := by
  field_simp
  ring

theorem negative (r q : ℝ) (hr : 0 < r) (hq : 0 < q) (hu : q < r+2) :
    q*(q-r-2)/(2*(r+4)) < 0 := by
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hq (by linarith)) (by positivity)

theorem clockDrift (r : ℝ) (hr : 0 < r) :
    -r/2+r*(r+2)/2/(r+4) = -r/(r+4) := by
  field_simp
  ring

theorem exponents :
    (1:ℝ)+3/2 = 5/2 ∧ 1+3/2+(4:ℝ) = 13/2 ∧
    (5/2:ℝ)/(5/2+4) = 5/13 ∧ (13/2:ℝ)/(13/2+4) = 13/21 := by norm_num

theorem stoppedBounds (V p : ℕ → ℝ) (lo hi : ℝ)
    (hlo : ∀ j, lo*p j ≤ V j-V (j+1)) (hhi : ∀ j, V j-V (j+1) ≤ hi*p j)
    (n : ℕ) :
    lo*(∑ j ∈ range n, p j) ≤ V 0-V n ∧ V 0-V n ≤ hi*(∑ j ∈ range n, p j) := by
  have eq : (∑ j ∈ range n, (V j-V (j+1))) = V 0-V n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  rw [← eq, mul_sum, mul_sum]
  exact ⟨sum_le_sum (fun j _ => hlo j), sum_le_sum (fun j _ => hhi j)⟩

theorem tail (V p : ℕ → ℝ) (lo hi : ℝ) (hl : 0 < lo)
    (hv : ∀ i, 0 ≤ V i) (hm : Antitone p)
    (hlo : ∀ j, lo*p j ≤ V j-V (j+1)) (hhi : ∀ j, V j-V (j+1) ≤ hi*p j)
    (n : ℕ) : lo*(n:ℝ)*p n ≤ V 0 := by
  have h := (stoppedBounds V p lo hi hlo hhi n).1
  have hsum : (n:ℝ)*p n ≤ ∑ j ∈ range n, p j := by
    have hh : ∑ _j ∈ range n, p n ≤ ∑ j ∈ range n, p j :=
      sum_le_sum fun j hj => hm (mem_range.mp hj).le
    simpa [nsmul_eq_mul] using hh
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsum hl.le).trans (h.trans (sub_le_self _ (hv n)))

theorem lowerExit (p L v x : ℝ) (hl : 0 < L)
    (hp : p*L ≤ v) (hv : v ≤ x) : p ≤ x/L :=
  (le_div_iff₀ hl).mpr (hp.trans hv)

theorem overshoot (b t r : ℝ) (h : b < t) (hr : 0 ≤ r)
    : b*(1+r) ≤ t*(1+r) := by
  exact mul_le_mul_of_nonneg_right h.le (by positivity)

theorem averaged (r q k I J : ℝ) (hr : 0 < r)
    (h : I-J = (r+3)*J) :
    k^2*(-q/2*I+q*(q+2)/2*J) = (k^2*I)*(q*(q-r-2)/(2*(r+4))) := by
  rw [phaseMoment r I J hr h]
  field_simp
  ring

theorem twoSidedDrift (s k D R g : ℝ) (hr : |R| ≤ k^2*D*s/2)
    (hg : g = -k^2*D*s+R) :
    (k^2*D*s)/2 ≤ -g ∧ -g ≤ 3*(k^2*D*s)/2 := by
  rw [abs_le] at hr
  constructor <;> linarith

theorem tinyTail (b v higher : ℝ) (hb : 0 < b) (hv : 0 ≤ v)
    (h : higher = v/b) (a : ℝ) (ha : b ≤ a) : v ≤ a*higher := by
  rw [h, ← mul_div_assoc, le_div_iff₀ hb]
  nlinarith

theorem silentFloor (x b X : ℝ) (hb : b ≤ x) (hx : X ≤ 1-x) :
    X+b ≤ 1 := by linarith

theorem fixedGap (b b₀ x : ℝ) (hb : 0 < b) (hb₀ : b₀/2 < b)
    (hx : x ≤ b₀/4) : x/b ≤ 1/2 := by
  apply (div_le_iff₀ hb).mpr
  linarith

theorem shiftedMoment (r I J loss : ℝ) (hr : 0 < r) (hl : 0 ≤ loss)
    (h : I-J-loss = (r+3)*J) : J ≤ I/(r+4) := by
  apply (le_div_iff₀ (by linarith : r+4 > 0)).mpr
  linarith

theorem uniformDrift (r q I J loss : ℝ) (hr : 0 < r)
    (hq : 0 < q) (hl : 0 ≤ loss) (h : I-J-loss = (r+3)*J) :
    -q/2*I+q*(q+2)/2*J ≤ I*(q*(q-r-2)/(2*(r+4))) := by
  have j := shiftedMoment r I J loss hr hl h
  rw [← coefficient r q hr]
  have m := mul_le_mul_of_nonneg_left j (show 0 ≤ q*(q+2)/2 by positivity)
  calc
    _ ≤ -q/2*I+q*(q+2)/2*(I/(r+4)) := by linarith
    _ = _ := by ring

theorem reduceRisk (p b v : ℝ) (hv : 0 < v) (h : p*(b*v) ≤ v) :
    p*b ≤ 1 := by
  apply le_of_mul_le_mul_right _ hv
  linarith

theorem conservativeOdds (x : ℝ) (hx : 0 < x) (hs : x^2 = 2) :
    1 - 1/(8*x) > 91/100 ∧ 1 - 1/(128*x) > 994/1000 := by
  have hb : 7/5 < x := by nlinarith
  constructor <;> field_simp <;> linarith

end
end RayGain
