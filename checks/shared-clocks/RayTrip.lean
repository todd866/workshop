import Mathlib

/-! First-step rewards for RayTrip. The extraction from the socket process
and finiteness of expected rewards are explained in CLOCK_RAY_TRIP.md. -/
namespace RayTrip
noncomputable section

def delay (r : ℝ) := 61/24+1/(18*r)+1573*r/288+1801*r^2/576+97*r^3/192+r^4/48
def count (r : ℝ) := 16/3+97*r/6+373*r^2/12+49*r^3/4+r^4

def rewards (r x y a b c d e : ℝ) : Fin 7 → ℝ :=
  ![24*(x-y), r*(y-x)+8*(y-a)+4*(y-b), 2*r*(a-y)+(a-c)+4*(a-d),
    2*r*(b-y)+4*(b-d), 3*r*(c-a), r*(2*(d-a)+(d-b))+(d-e), 4*r*(e-d)+e]

/-- Multipliers for the seven reward equations starting from empty. -/
def combine (r : ℝ) (u : Fin 7 → ℝ) :=
  let t := 1+4*r
  let v := 1+r/2+3*r^2*t/2
  (u 0)/24 + (v/12)*(u 1+r*u 0/24) +
    (1/6+r*t/2)*(u 2+u 4/(3*r)) + (1/12+r*t/4)*u 3 + t*u 5 + u 6

theorem eliminate (r x y a b c d e : ℝ) (hr : 0 < r) :
    combine r (rewards r x y a b c d e) = x := by
  simp [combine, rewards]
  field_simp
  ring

theorem elapsed (r x y a b c d e : ℝ) (hr : 0 < r)
    (h : rewards r x y a b c d e = fun _ => 1) : x = delay r := by
  rw [← eliminate r x y a b c d e hr, h]
  simp [combine, delay]
  field_simp
  ring

theorem events (r x y a b c d e : ℝ) (hr : 0 < r)
    (h : rewards r x y a b c d e =
      ![24,12+r,5+2*r,4+2*r,3*r,1+3*r,1+4*r]) : x = count r := by
  rw [← eliminate r x y a b c d e hr, h]
  simp [combine, count]
  field_simp
  ring

def slope (r : ℝ) := -1/18+1573*r^2/288+1801*r^3/288+97*r^4/64+r^5/12

theorem bracket : slope (95/1000) < 0 ∧ 0 < slope (96/1000) := by
  norm_num [slope]

theorem countRises {a b : ℝ} (ha : 0 < a) (h : a < b) : count a < count b := by
  unfold count
  linarith [pow_le_pow_left₀ ha.le h.le 2, pow_le_pow_left₀ ha.le h.le 3,
    pow_le_pow_left₀ ha.le h.le 4]

theorem minimum {r x : ℝ} (hr : 0 < r) (hx : 0 < x) (ne : x ≠ r)
    (root : slope r = 0) : delay r < delay x := by
  have eq : delay x - delay r - (x-r)*slope r/r^2 =
      (x-r)^2 * (1/(18*x*r^2)+1801/576+97*(x+2*r)/192+(x^2+2*x*r+3*r^2)/48) := by
    unfold delay slope
    field_simp
    ring
  rw [root, mul_zero, zero_div, sub_zero] at eq
  apply sub_pos.mp
  rw [eq]
  have h := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
  positivity

theorem bestRate :
    ∃ r : ℝ, 95/1000 < r ∧ r < 96/1000 ∧
      ∀ x : ℝ, 0 < x → x ≠ r → delay r < delay x := by
  have h : Continuous slope := by unfold slope; fun_prop
  obtain ⟨r, ⟨l,u⟩, root⟩ := intermediate_value_Icc
    (show (95/1000 : ℝ) ≤ 96/1000 by norm_num) h.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (slope (95/1000)) (slope (96/1000)) from
      ⟨bracket.1.le, bracket.2.le⟩)
  refine ⟨r, lt_of_le_of_ne l ?_, lt_of_le_of_ne u ?_, fun _ hx ne =>
    minimum (by linarith) hx ne root⟩
  · intro eq
    rw [← eq] at root
    exact bracket.1.ne root
  · intro eq
    rw [eq] at root
    exact bracket.2.ne root.symm

theorem triangle (r x y a b c d e : ℝ) (hr : 0 < r)
    (h : rewards r x y a b c d e = ![0,0,0,0,1,0,0]) :
    x = 1/(18*r)+(1+4*r)/6 := by
  rw [← eliminate r x y a b c d e hr, h]
  simp [combine]
  field_simp
  ring

end
end RayTrip
