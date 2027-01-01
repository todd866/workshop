import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! KIT_VACANCY.md. Conditional on terminal dividends and block transition
rates. The graph, local rate enumeration and finite endpoint tests are separate. -/
namespace KitVacancy

theorem legal_lottery {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 40)
    (hq : 0 ≤ q) (hq' : q ≤ 40) :
    0 ≤ 1/2+(p-q)/80 ∧ 1/2+(p-q)/80 ≤ 1 := by
  constructor <;> linarith

theorem lottery_scale (a b : ℝ) :
    2*((1:ℝ)/2 + (a/64-b/64)/80) = 1+(a-b)/2560 := by ring

theorem social_window (g fee : ℝ) :
    (g/3-fee < 0 ∧ 0 < (g/3-fee)+g/3) ↔ g/3 < fee ∧ fee < 2*g/3 := by
  constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith

theorem boundary_contrasts {a b : ℝ} (neg : a < 0) (pos : 0 < a+b) :
    a-b < 0 ∧ a+b > 0 ∧ a+2*b > 0 := by
  exact ⟨by linarith, pos, by linarith⟩

-- Harmonic equation for the birth-death chain, retaining the self-loop.
theorem harmonic (up down prev here next : ℝ)
    (ratio : up*(next-here) = down*(here-prev)) :
    up*next+down*prev+(1-up-down)*here = here := by linarith

-- A geometric tail plus a constant gives a recurrence whose successive
-- differences contract. The coefficient of the geometric tail may be negative.
theorem geometric_step (A B r : ℝ) (m : ℕ) :
    A+B*r^(m+1) = r*(A+B*r^m)+(1-r)*A := by
  rw [pow_succ]
  ring

theorem contract {x y z r c : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (h : y = r*x+c) (j : z = r*y+c) (d : y-x < 1) : z-y < 1 := by
  have e : z-y = r*(y-x) := by linarith
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left d.le hr]

theorem persists (D : ℕ → ℝ) {r c : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (step : ∀ m : ℕ, D (m+1) = r*D m+c)
    (before : 10 < D 0) (after : D 1 < 11) (m : ℕ) :
    D (m+1) < 11+(m:ℝ) ∧ D (m+1)-D m < 1 := by
  induction m with
  | zero => simp only [Nat.cast_zero, add_zero]; exact ⟨after, by linarith⟩
  | succ m ih =>
    have h := contract hr hr' (step m) (step (m+1)) ih.2
    rw [Nat.cast_succ]
    exact ⟨by linarith [ih.1], h⟩

theorem beats_neutral {D n : ℝ} (hd : 0 < D) (hn : 0 < n) :
    1/n < 1/D ↔ D < n := by
  rw [div_lt_div_iff₀ hn hd]
  simp

end KitVacancy
