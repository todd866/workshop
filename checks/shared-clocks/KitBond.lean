import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Two trays and assortative copying. The balance equations are for
unnormalised weights, not jump probabilities. See KIT_BOND.md for the
finite-stock lift, path arguments and exact polynomial certificate. -/
namespace KitBond
noncomputable section

def num (a b : ℝ) :=
  96+92*a+20*b+30*a*b-22*b^2-2*a^2-6*(a^3+b^3)-3*a*b*(a+b)

def moves (a b : ℝ) :=
  1440+1164*(a+b)+716*a*b+142*(a^2+b^2)-50*(a^3+b^3)
    +42*a*b*(a+b)-8*(a^4+b^4)-12*a*b*(a^2+b^2)-8*a^2*b^2

def offers (a b : ℝ) :=
  576+356*(a+b)+150*a*b-6*(a^2+b^2)-18*(a^3+b^3)-9*a*b*(a+b)

def empty (a b : ℝ) :=
  768+480*(a+b)+224*a*b-32*(a^2+b^2)-32*(a^3+b^3)-16*a*b*(a+b)

def alone (a b : ℝ) :=
  576+272*a+416*b+136*a*b+16*b^2-24*a^2-16*(a^3+b^3)-8*a*b*(a+b)

def both (a b : ℝ) :=
  384+256*(a+b)+16*(a^2+b^2)+104*a*b-8*(a^3+b^3)-4*a*b*(a+b)

/-- Incoming and outgoing weights at all four occupancy patterns. -/
theorem balance (a b : ℝ) :
    let k := 2-a-b
    let x := empty a b
    let y := alone a b
    let z := alone b a
    let t := both a b
    x*(8+2*a+2*b+k) = y*(4+4*a)+z*(4+4*b)+t*(4*k) ∧
    y*(8+4*a+2*b) = x*(4+2*a)+t*(4+4*b) ∧
    z*(8+4*b+2*a) = x*(4+2*b)+t*(4+4*a) ∧
    t*(8+4*a+4*b+4*k) = x*k+y*(4+2*b)+z*(4+2*a) := by
  dsimp [empty, alone, both]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem denominators (a b : ℝ) :
    let x := empty a b
    let y := alone a b
    let z := alone b a
    let t := both a b
    x-y+z-t = 4*num a b ∧ x+y+z+t = 4*offers a b ∧
    x*(10+a+b)+y*(8+4*a+2*b)+z*(8+4*b+2*a)+16*t = 16*moves a b := by
  dsimp [empty, alone, both, num, offers, moves]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- With solo transfer disabled the common change is independent of
the two local starting heights. -/
theorem common_change {x y x' y' c : ℤ} (hx : x' = x+c) (hy : y' = y+c) :
    x'-y' = x-y := by omega

theorem load_gap {x y t s u v : ℤ} (gap : x-y = (t-s)-(u-v))
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht' : t ≤ 1) (hs' : s ≤ 1) (hu' : u ≤ 1) (hv' : v ≤ 1) :
    -2 ≤ x-y ∧ x-y ≤ 2 := by omega

def W (a b : ℝ) := num a b / moves a b
def J (a b : ℝ) := num a b / offers a b

def gain (w : ℝ → ℝ → ℝ) (x a b r : ℝ) :=
  r*(w x x-w a a)+(1-r)*(w x b-w a b)

/-- p is the frequency of fully joint producers among random partners. -/
theorem binary_gap (p r : ℝ) :
    p*gain W 0 1 0 r + (1-p)*gain W 0 1 1 r =
      (84*r + (1-r)*(29*p-30))/3360 := by
  norm_num [gain, W, num, moves]
  ring

theorem rare_zero (r : ℝ) : 0 < gain W 0 1 1 r ↔ 5/19 < r := by
  have h := binary_gap 0 r
  constructor <;> intro g <;> linarith

theorem rare_one (r : ℝ) : 0 < gain W 1 0 0 r ↔ r < 1/85 := by
  have h := binary_gap 1 r
  have rev : gain W 1 0 0 r = -gain W 0 1 0 r := by unfold gain; ring
  constructor <;> intro g <;> linarith

theorem threshold_quarter (p : ℝ) :
    0 < p*gain W 0 1 0 (1/4)+(1-p)*gain W 0 1 1 (1/4) ↔ 2/29 < p := by
  rw [binary_gap]
  constructor <;> intro h <;> linarith

theorem half_beats_solo {b : ℝ} (hb : b=0 ∨ b=1/2 ∨ b=1) :
    1/800 < gain W (1/2) 1 b (1/4) := by
  rcases hb with rfl|rfl|rfl <;> norm_num [gain,W,num,moves]

theorem zero_beats_half {b : ℝ} (hb : b=0 ∨ b=1/2) :
    1/20000 < gain W 0 (1/2) b (1/4) := by
  rcases hb with rfl|rfl <;> norm_num [gain,W,num,moves]

theorem solo_background : -(1/500) < gain W 0 (1/2) 1 (1/4) := by
  norm_num [gain,W,num,moves]

theorem offers_reverse {b : ℝ} (hb : b=0 ∨ b=1/2 ∨ b=1) :
    1/250 < gain J 1 (1/2) b (1/4) ∧ 1/250 < gain J 1 0 b (1/4) := by
  rcases hb with rfl|rfl|rfl <;> norm_num [gain,J,num,offers]

theorem tail_gain {f : ℝ} (hf : f ≤ 1/1000) :
    1/100000 < (1-f)*(1/20000)-f*(1/500)-2*(3/1000000+3/200000) := by
  linarith

theorem budget_flip {c : ℝ} (hc : 0 ≤ c) :
    3/(41+21*c) < 1/(15+6*c) ↔ 4/3 < c := by
  rw [div_lt_div_iff₀ (by linarith : 0 < 41+21*c) (by linarith : 0 < 15+6*c)]
  constructor <;> intro h <;> linarith

theorem rep_ratio {x y u v w g : ℝ} (hy : 0 < y) (hv : 0 < v)
    (hw : 0 < w) (hx : 0 ≤ x) (hub : u ≤ v*(1-g)) :
    (x*u/w)/(y*v/w) ≤ (x/y)*(1-g) := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hub hx]

/-- A change to one conductance in a row with a bounded corrector. -/
theorem edge_bias {w d δ h e : ℝ} (hw : 0 ≤ w) (hw' : w ≤ d+δ)
    (he : 0 ≤ e) (hd : |δ| ≤ e*w) (hh : |h| ≤ 3) :
    |δ*h| ≤ 3*e*(d+δ) := by
  rw [abs_mul]
  calc
    _ ≤ e*w*3 := mul_le_mul hd hh (abs_nonneg _) (mul_nonneg he hw)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hw' he]

theorem finite_moves {m q expected offset : ℝ}
    (hm : 200000 ≤ m)
    (hb : |expected - m*q + offset| ≤ 3*m/1000000)
    (ho : |offset| ≤ 3) :
    |expected/m-q| ≤ 3/1000000+3/200000 := by
  have pos : 0 < m := by linarith
  rw [abs_le] at hb ho ⊢
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ pos]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ pos]
    linarith

/-- First-order test for an arbitrarily small private outlet. -/
theorem rare_slope (r : ℝ) :
    (0 ≤ 648*r - 216*(1-r) ↔ 1/4 ≤ r) ∧
    (0 ≤ 40*r - 196*(1-r) ↔ 49/59 ≤ r) := by
  constructor <;> constructor <;> intro h <;> linarith

/-- In units where loading has weight four, each row has private
weight between 2(a+b) and 4(a+b). Total weight is in [8,16]. -/
theorem escape_bounds {a b d solo : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lo : 2*(a+b) ≤ solo) (hi : solo ≤ 4*(a+b))
    (dl : 8 ≤ d) (du : d ≤ 16) :
    (a+b)/8 ≤ solo/d ∧ solo/d ≤ (a+b)/2 := by
  have dp : 0 < d := by linarith
  rw [le_div_iff₀ dp, div_le_iff₀ dp]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left du (add_nonneg ha hb)]
  · nlinarith [mul_le_mul_of_nonneg_left dl (add_nonneg ha hb)]

theorem survival {p : ℕ → ℝ} {s : ℝ} (hu : s ≤ 2)
    (start : p 0 = 1)
    (lower : ∀ j, (1-s/2)*p j ≤ p (j+1))
    (upper : ∀ j, p (j+1) ≤ (1-s/8)*p j) (m : ℕ) :
    1-(m : ℝ)*s/2 ≤ p m ∧ p m ≤ (1-s/8)^m := by
  induction m with
  | zero => simp [start]
  | succ m ih =>
    rw [Nat.cast_succ, pow_succ]
    constructor
    · have h := mul_le_mul_of_nonneg_left ih.1 (by linarith : 0 ≤ 1-s/2)
      have hsq := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg s)
      linarith [lower m]
    · exact (upper m).trans (by
        rw [mul_comm ((1-s/8)^m)]
        exact mul_le_mul_of_nonneg_left ih.2 (by linarith))

/-- Stationary proposal weights convert to a hazard per accepted move. -/
theorem hazard_limit {x y z t : ℝ} (h : x+y+z+t=1)
    (h₀ : 10*x=4*y+4*z+8*t) (h₁ : 8*y=4*x+4*t)
    (h₂ : 8*z=4*x+4*t) :
    (2*x+2*z+4*y+4*t)/(10*x+8*y+8*z+16*t) = 17/60 := by
  have a : x=1/3 := by linarith
  have b : y=1/4 := by linarith
  have c : z=1/4 := by linarith
  have d : t=1/6 := by linarith
  rw [a,b,c,d]
  norm_num

theorem mixed_window :
    let k : ℝ := 3/20
    let v : ℝ := 17/60
    (k/(k+2*v)+(k/(k+v))^2)/2 = 9567/58136 := by norm_num

end
end KitBond
