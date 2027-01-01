import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebra and finite certificates for KIT_WHEEL.md.
The crossing law, stopping estimates and population interpretation are analytical inputs. -/
namespace KitWheel

theorem kick (z r : ℝ) (hz : z ^ 2 = 1) :
    (r + z) ^ 2 - r ^ 2 = 1 + 2*r*z := by nlinarith

def single (t h l : ℝ) := 3*t - 2*(h+l)
noncomputable def doublePay (h : ℝ) := h/2
noncomputable def missed (t h l : ℝ) := 2*t - 3*h/2 - l
noncomputable def loss (a b t h l : ℝ) := (a+2*b)*t/3 - (a*single t h l + b*doublePay h)

theorem loss_identity (a b t h l : ℝ) :
    3*loss a b t h l = (b-4*a)*missed t h l + (b+2*a)*l := by
  unfold loss missed single doublePay
  ring

theorem record_identity (t h l : ℝ) :
    single t h l + doublePay h - t = missed t h l - l := by
  unfold single doublePay missed
  ring

theorem record_of_work (a b t h l : ℝ) (ha : 0 < a) (hb : 4*a < b)
    (hu : 0 ≤ missed t h l) (hl : 0 ≤ l) :
    (b-4*a) * |single t h l + doublePay h - t| ≤ 3*loss a b t h l := by
  rw [record_identity, loss_identity]
  have hx : 0 ≤ b-4*a := by linarith
  have hy := mul_nonneg hx hl
  have hz := mul_nonneg hx hu
  have hw := mul_nonneg ha.le hl
  rcases le_total l (missed t h l) with h₁ | h₁
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
    linarith

theorem no_slack (a b t h l : ℝ) (ha : 0 < a) (hb : 4*a < b)
    (hu : 0 ≤ missed t h l) (hl : 0 ≤ l) :
    loss a b t h l = 0 ↔ missed t h l = 0 ∧ l = 0 := by
  have eq := loss_identity a b t h l
  constructor
  · intro e
    have hz := mul_nonneg (sub_pos.mpr hb).le hu
    have hx : 0 < b+2*a := by linarith
    have hy := mul_nonneg hx.le hl
    constructor
    · by_contra h'
      have := mul_pos (sub_pos.mpr hb) (lt_of_le_of_ne hu (Ne.symm h'))
      linarith
    · by_contra h'
      have := mul_pos hx (lt_of_le_of_ne hl (Ne.symm h'))
      linarith
  · rintro ⟨h₁,h₂⟩
    subst l
    rw [h₁] at eq
    linarith

theorem founder_split (p r a d ds dd : ℝ) :
    p*(1-p)*r*(a*ds+d*dd) + p*(1-p)*(1-r)*a*ds =
    p*(1-p)*(a*ds+(d*r)*dd) := by ring

theorem uphill (a b : ℝ) (ha : 0 < a) (hb : 7*a < b) :
    72*a < 16*a+8*b ∧ 16*a+8*b < 12*b ∧ 12*b < 6*a+12*b ∧
    6*a+12*b < 4*a+14*b ∧ 4*a+14*b < 10*a+14*b ∧
    10*a+14*b < 8*a+16*b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem valley (a b : ℝ) (h₁ : 4*a < b) (h₂ : b < 7*a) :
    16*a+8*b < 72*a ∧ 72*a < 8*a+16*b := by constructor <;> linarith

def denom (x y : ℝ) := 2+x-x*y
def extra (c x y : ℝ) := 3*c*x*(2-y) - 2*(1-c)*y*(2-x)
def numerator (c x y : ℝ) := extra c x y * denom y x + extra c y x * denom x y

theorem static_middle (x y : ℝ) :
    5 * numerator (2/5) x y = -12 * (x-y)^2 := by
  unfold numerator denom extra
  ring

theorem static_end (x y : ℝ) :
    3 * denom x y * denom y x - numerator 1 x y = 3*(2-x)*(2-y)*(1-x*y) := by
  unfold numerator denom extra
  ring

abbrev Row := List ℕ × List ℤ × List ℤ

-- Each list gives 12 times two rates per three crossings, then two potentials.
def path : List Row := [
  ([0,0,0,0,0,0,0,0,0,0],
   [36,0,36,36,36,36,36,36,0,0,0,0,-36,-36,-36,-36,-36,-36,0,-36,-36,0],
   [36,0,36,36,36,36,36,36,0,0,0,0,-36,-36,-36,-36,-36,-36,0,-36,-36,0]),
  ([3,0,0,0,0,0,0,0,0,0],
   [4,8,4,36,52,36,52,36,16,0,16,0,-28,-36,-40,-36,-40,-36,-4,-36,-40,0],
   [12,0,-12,36,60,36,60,36,24,0,24,0,-36,-36,-36,-36,-36,-36,0,-36,-36,0]),
  ([3,3,0,0,0,0,0,0,0,0],
   [0,6,0,0,36,36,36,36,0,0,0,0,-30,-54,-48,-36,-48,-36,-12,-36,-48,0],
   [0,6,0,0,36,36,36,36,0,0,0,0,-42,-18,-24,-36,-24,-36,12,-36,-24,0]),
  ([3,3,0,0,0,0,1,0,0,0],
   [6,6,6,-18,24,36,24,36,24,0,-12,0,-30,-54,-48,-36,-48,-36,-12,-36,-48,0],
   [0,6,0,0,36,36,36,36,36,0,0,0,-42,-18,-24,-36,-24,-36,-6,-36,-24,0]),
  ([3,3,3,0,0,0,1,0,0,0],
   [4,8,4,-12,4,36,28,36,16,0,-8,0,-28,-60,-28,-36,-52,-36,-4,-36,-52,0],
   [0,6,0,0,0,36,36,36,36,0,0,0,-42,-18,-42,-36,-24,-36,-6,-36,-24,0]),
  ([3,3,3,0,0,0,1,0,0,2],
   [4,8,-20,-36,-20,12,4,12,-8,-24,-32,0,-4,-36,-4,-12,-28,-12,20,-12,-28,0],
   [6,6,-42,-18,-42,0,12,0,-6,-36,-24,0,-42,-18,-42,-36,-24,-36,-6,-36,-24,0]),
  ([3,3,3,0,0,3,1,0,0,2],
   [4,8,-20,-36,-20,12,4,-36,-8,-24,-32,0,-4,-36,-4,-12,-28,-36,20,-12,-28,0],
   [4,8,-28,-12,-28,12,20,-12,8,-24,-16,0,-56,-24,-56,-48,-32,-24,-20,-48,-32,0])]

def checkStep (w : List ℕ) (fav : ℕ) (v : List ℤ) (i : ℕ) : Bool :=
  let s := i % 2
  let j := w[i]?.getD 0
  let nxt := if j = 3 then 3+s else j
  let lo := if s = fav then 2*nxt else 2*nxt+fav
  let hi := if s = fav then 2*nxt+1 else 2*nxt+fav
  let check := fun (u : ℕ) (paid : Bool) =>
    let pot := fun (k : ℕ) => v[2+10*u+k]?.getD 0
    decide (2*pot i - pot lo - pot hi = (if paid then 72 else 0) - 2*(v[u]?.getD 0))
  decide (j < (if i < 6 then 4 else 3)) &&
    check 0 (decide (i < 6 ∧ j < 3)) && check 1 (decide (i/2 = 3+s))

def verify (r : Row) : Bool :=
  decide (r.1.length = 10 ∧ r.2.1.length = 22 ∧ r.2.2.length = 22) &&
    (List.range 10).all (checkStep r.1 0 r.2.1) &&
    (List.range 10).all (checkStep r.1 1 r.2.2)

set_option maxHeartbeats 1600000 in
theorem certificates : path.all verify = true := by decide +kernel

def totals (r : Row) : ℤ × ℤ :=
  let total := fun (k : ℕ) => (r.2.1[k]?.getD 0) + (r.2.2[k]?.getD 0)
  (total 0, total 1)

theorem rates : path.map totals =
    [(72,0),(16,8),(0,12),(6,12),(4,14),(10,14),(8,16)] := by decide +kernel

def counts (v : List ℤ) : ℤ := (v[0]?.getD 0) + (v[1]?.getD 0)

theorem directional_counts :
    path.map (fun r => (counts r.2.1, counts r.2.2)) =
    [(36,36),(12,12),(6,6),(12,6),(12,6),(12,12),(12,12)] := by decide +kernel

theorem single_edits :
    (path.zip path.tail).all (fun p =>
      ((p.1.1.zip p.2.1).filter (fun z => z.1 != z.2)).length == 1) = true := by
  decide +kernel

end KitWheel
