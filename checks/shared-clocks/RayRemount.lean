import Mathlib

/-! Paid contact and separation. See CLOCK_RAY_REMOUNT.md for the
dynamics, sampling and comparison with independent branching. -/
namespace RayRemount
noncomputable section

def load (x : ℝ) := (9-x^2)/8
def tol : ℝ := 1/1024

/-- Work with cosines multiplied by the intended sign. -/
theorem closeTip {x y z : ℝ} (hy : y ≤ 1) (hz : z ≤ 1)
    (hs : 0 < x+y+z) (h : load (x+y+z) ≤ tol) :
    1-2*tol ≤ x := by
  unfold load tol at *
  have h' : 3-2*(1/1024 : ℝ) ≤ x+y+z := by
    by_contra! hl
    nlinarith [mul_pos hs (sub_pos.mpr hl)]
  linarith

theorem attachment {x : ℝ} (hx : 1-2*tol ≤ x) (hu : x ≤ 1) :
    1 ≤ load x ∧ load x ≤ 1 + tol/2 := by
  unfold load tol at *
  constructor <;> nlinarith

theorem defect {s : ℝ} (hs : 0 < s) (h : load s ≤ tol) :
    3-s ≤ 2*tol := by
  unfold load tol at *
  by_contra! hl
  nlinarith [mul_pos hs (show 0 < 3-2*(1/1024)-s by linarith)]

theorem cap (s : ℝ) : load s ≤ 3*(3-s)/4 := by
  unfold load
  nlinarith [sq_nonneg (s-3)]

theorem regroup {x y z a b c : ℝ}
    (hx : 3-x ≤ 2*tol) (hy : 3-y ≤ 2*tol) (hz : 3-z ≤ 2*tol)
    (hs : a+b+c = x+y+z) :
    load a + load b + load c ≤ 9*tol/2 := by
  linarith [cap a, cap b, cap c]

theorem remount {x y z : ℝ} (hx : 1-2*tol ≤ x) (hy : 1-2*tol ≤ y)
    (hz : 1-2*tol ≤ z) :
    1 < x+y+z ∧ load (x+y+z) ≤ 9*tol/2 := by
  unfold load tol at *
  constructor <;> nlinarith [sq_nonneg (x+y+z-3)]

theorem separate {x u : ℝ} (hx : x ≤ 3*tol) (hu : u ≤ 9*tol/2) :
    x+u < 1 := by unfold tol at *; linarith

theorem expense {a b c d e f : ℝ}
    (ha : a ≤ 1+tol/2) (hb : b ≤ 1+tol/2) (hc : c ≤ 1+tol/2)
    (hd : d+e+f ≤ 9*tol/2) :
    a+b+c+d+e+f ≤ 3+6*tol := by linarith

theorem paid {L : ℝ} (h : 387 < L) :
    128*(3+6*tol) < L := by unfold tol; linarith

theorem shortfall {L k : ℝ} (h : L < 388) (hk : 3 ≤ k) :
    L-(7/2)*k < 128*3 := by linarith

def board (r c : ℕ) := r*(3-c)+(3-r)*c

theorem gap : (List.range 4).all (fun r => (List.range 4).all (fun c =>
    let k := board r c
    decide (k = 0 ∨ k = 9 ∨ (3 ≤ k ∧ k ≤ 6)))) = true := by decide +kernel

def hit (p : ℝ) := p*(2-p)
def offspring (p : ℝ) := 3*hit p
def pgf (a t : ℝ) := 1-a+a*t^3

theorem twoTries (p : ℝ) : 1-(1-p)^2 = hit p := by unfold hit; ring

theorem chances {p q : ℝ} (hp : p ≤ q) (hq : q ≤ 1) :
    hit p ≤ hit q := by
  unfold hit
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 2-q-p by linarith)]

theorem limiting :
    offspring (25/108) = 4775/3888 ∧
    offspring (415/3456) = 2696255/3981312 ∧
    offspring (181/1024) = 1013781/1048576 := by norm_num [offspring,hit]

theorem slack :
    39/100 < hit (25/108 - 1/200) ∧
    offspring (415/3456 + 1/200) < 1 ∧
    offspring (181/1024 + 1/200) < 1 ∧
    3*(25/108 + 1/200 : ℝ) < 1 := by norm_num [offspring,hit]

theorem preserve {a x : ℝ} (ha : 39/100 ≤ a) (hx : x ≤ 17/20) :
    pgf a x ≤ 17/20 := by
  have le := pow_le_pow_left₀ (show 0 ≤ max x 0 by simp)
    (show max x 0 ≤ 17/20 by exact max_le hx (by norm_num)) 3
  have cube : x^3 ≤ (17/20 : ℝ)^3 := by
    by_cases h : 0 ≤ x
    · simpa [max_eq_left h] using le
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sq_nonneg x)]
  unfold pgf
  nlinarith [mul_le_mul_of_nonneg_left cube (show 0 ≤ a by linarith)]

theorem finiteBound (n : ℕ) :
    (pgf (39/100))^[n] 0 ≤ 17/20 := by
  induction n with
  | zero => simp; norm_num
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact preserve le_rfl ih

theorem decay {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    1-pgf a x ≤ 3*a*(1-x) := by
  unfold pgf
  have t : 0 ≤ (1-x)^2*(x+2) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith [mul_nonneg ha t]

end
end RayRemount
