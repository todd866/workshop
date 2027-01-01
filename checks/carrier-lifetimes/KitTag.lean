import Mathlib

/-! The constitutive returns and limiting arguments are derived in KIT_TAG.md. -/
namespace KitTag
noncomputable section

/-- A focal extra label doubles the weight for each occupied packet.
The rest of the population can already use either alphabet. -/
def gain (a b c : ℝ) := (2*b+8*c)/(a+2*b+4*c) - (b+2*c)/(a+b+c)

theorem tilt {a b c : ℝ} (h : a+b+c ≠ 0) (g : a+2*b+4*c ≠ 0) :
    gain a b c = (a*b+6*a*c+2*b*c)/((a+2*b+4*c)*(a+b+c)) := by
  unfold gain
  rw [div_sub_div _ _ g h]
  congr 1
  ring

def bonus (t : ℝ) := t*(1-t)/(1+t)

theorem full_lap {t : ℝ} (ht : 1/2 ≤ t) :
    gain 0 (1-t) t = bonus t := by
  unfold gain bonus
  have p : 0 < 1+t := by linarith
  rw [show (0:ℝ)+2*(1-t)+4*t = 2*(1+t) by ring]
  rw [show (0:ℝ)+(1-t)+t = 1 by ring]
  field_simp
  ring

theorem decreasing {x y : ℝ} (hx : 1/2 ≤ x) (h : x < y) :
    bonus y < bonus x := by
  unfold bonus
  have hp : 0 < 1+x := by linarith
  have hq : 0 < 1+y := by linarith
  rw [div_lt_div_iff₀ hq hp]
  have a : 0 < x*y := mul_pos (by linarith) (by linarith)
  have b : 0 < x+y+x*y-1 := by linarith
  nlinarith only [mul_pos (sub_pos.mpr h) b]

/-- Tilting a distribution on the occupied fraction by 1+x increases
its mean strictly if there was nonzero variance. -/
theorem tilt_mean {x second : ℝ} (hx : 0 ≤ x) (hv : x^2 < second) :
    x < (x+second)/(1+x) := by
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem alone : bonus (1/2) = 1/6 := by norm_num [bonus]

def advantage (r b : ℝ) := r*(1/2) + (1-r)*b - 1/4

theorem rare (r : ℝ) : 0 < advantage r (bonus (1/2)) ↔ 1/4 < r := by
  rw [alone]
  unfold advantage
  constructor <;> intro h <;> linarith

theorem common (r : ℝ) : 0 < advantage r 0 ↔ 1/2 < r := by
  unfold advantage
  constructor <;> intro h <;> linarith

theorem interval (r : ℝ) :
    0 < advantage r (bonus (1/2)) ∧ advantage r 0 < 0 ↔ 1/4 < r ∧ r < 1/2 := by
  rw [rare]
  unfold advantage
  constructor <;> rintro ⟨h,g⟩ <;> exact ⟨h, by linarith⟩

theorem target (b : ℝ) : advantage (3/8) b = 0 ↔ b = 1/10 := by
  unfold advantage
  constructor <;> intro h <;> linarith

theorem ordered {r b c : ℝ} (hr : r < 1) (h : b < c) :
    advantage r b < advantage r c := by
  unfold advantage
  nlinarith

theorem frequency_change {p a b : ℝ} (hp : 0 < p) (hq : p < 1)
    (h : 0 < p*a + (1-p)*b) :
    p < p*a / (p*a+(1-p)*b) ↔ b < a := by
  rw [lt_div_iff₀ h]
  have pos := mul_pos hp (sub_pos.mpr hq)
  rw [← sub_pos, show p*a-p*(p*a+(1-p)*b) = p*(1-p)*(a-b) by ring,
      mul_pos_iff_of_pos_left pos, sub_pos]

end
end KitTag
