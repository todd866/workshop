import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Local arithmetic and selection inequalities for KIT_BRAID.md.
    The event graph and macroscopic selection argument are in the note. -/
namespace KitBraid

def left2 (v n : Fin 2) := decide (1 ≤ (v.val + 2 - n.val) % 2)
def left5 (v n : Fin 5) := decide (2 ≤ (v.val + 10 - 2*n.val) % 5)

theorem opposite : ∀ n : Fin 2, left2 1 n ≠ left2 0 n := by decide

theorem varied : ∀ n : Fin 5,
    left5 2 n ≠ left5 4 n ∨ left5 0 n ≠ left5 4 n := by decide

-- With at most two distinct phases there is a layer when everyone
-- wants the left end first, including on a perfectly alternating ring.
theorem two_fail : ∀ a b : Fin 5, ∃ n : Fin 5,
    left5 a n = true ∧ left5 b n = true := by decide

-- A and B see opposite internal precedences when just one offset
-- matches the layer. The two rungs can close the resulting square.
def blocked (a b : Fin 3) (x : Fin 2) (y : Fin 5) (n : ℕ) :=
  let l := left2 x ⟨n%2, by omega⟩
  let r := left5 y ⟨n%5, by omega⟩
  ((n%3 == a.val) && l && !r) || ((n%3 == b.val) && !l && r)

set_option maxHeartbeats 2500000 in
theorem obstruction : ∀ (a b : Fin 3) (x : Fin 2) (y : Fin 5), a ≠ b →
    ∃ n : Fin 11, blocked a b x y n.val = true := by decide

theorem single_anchor : ∀ (t p c : Fin 3), t-p=c ↔ p=t-c := by decide

-- One asynchronous switch inside an equal or alternating four-letter
-- window leaves both a repeated and a changed letter next to one another.
def mix (a b c d : Bool) :=
  (a=b ∨ b=c ∨ c=d) ∧ (a≠b ∨ b≠c ∨ c≠d)

theorem switch_preserves (a b : Bool) : mix a (!b) a b := by
  cases a <;> cases b <;> simp [mix]

theorem switch_needed (a b c d : Bool) (h : ¬ mix a b c d) :
    a=c ∧ b=d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [mix]

theorem cap_shortfall (n moves : ℕ) (h : moves ≤ 10 + n/2 + 2) :
    moves < 13 + n/2 := by omega

-- Supporting-line inequality for powers, allowing either order of x,y.
theorem tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    ((n:ℝ)+1)*x^n*(y-x) ≤ y^(n+1) - x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have h := mul_le_mul_of_nonneg_left ih hy
    have g : 0 ≤ ((n:ℝ)+1)*x^n*(y-x)^2 := by positivity
    rw [pow_succ y (n+1), pow_succ x (n+1), pow_succ x n, pow_succ y n]
    rw [pow_succ y n, pow_succ x n] at h
    linarith

-- Even N=2m with m=n+2. The derivative of the conditional failure
-- probability p^(2m-1) + p^(m-1) (1-p)^m is strictly positive inside.
theorem even_slope (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (n : ℕ) :
    0 < (2*(n:ℝ)+3)*p^(2*n+2) + p^n*
      (((n:ℝ)+1)*q^(n+2) - ((n:ℝ)+2)*p*q^(n+1)) := by
  have h := tangent q p hq hp.le (n+1)
  push_cast at h
  rw [pow_succ q (n+1)] at h ⊢
  have aux : -p^(n+2) ≤
      ((n:ℝ)+1)*(q^(n+1)*q) - ((n:ℝ)+2)*p*q^(n+1) := by linarith
  have g := mul_le_mul_of_nonneg_left aux (show 0 ≤ p^n by positivity)
  have eq : p^n*p^(n+2) = p^(2*n+2) := by
    rw [← pow_add, show n+(n+2)=2*n+2 by omega]
  rw [mul_neg, eq] at g
  have z : 0 < (2*(n:ℝ)+2)*p^(2*n+2) := by positivity
  linarith

-- For three loops, the costly private order has relative return 5/6.
noncomputable def update (p : ℝ) := 5*(1+p)/(17-p)

theorem three (p : ℝ) (hp : 0 < p) (hu : p < 1) :
    5*p*(1-p^2)/(5*p*(1-p^2)+6*(1-p)*(1-(1-p)^2)) = update p := by
  have z : 0 < 5*p*(1-p^2)+6*(1-p)*(1-(1-p)^2) := by
    rw [show 5*p*(1-p^2)+6*(1-p)*(1-(1-p)^2)=p*(1-p)*(17-p) by ring]
    exact mul_pos (mul_pos hp (by linarith)) (by linarith)
  unfold update
  rw [div_eq_div_iff z.ne' (show 17-p ≠ 0 by linarith)]
  ring

theorem gain (p : ℝ) (hu : p < 1) :
    p < update p ↔ 0 < p^2-12*p+5 := by
  unfold update
  rw [lt_div_iff₀ (by linarith : 0 < 17-p)]
  constructor <;> intro h <;> nlinarith

theorem repair_loss (p : ℝ) (hp : 0 < p) (hu : p < 1) :
    5*p/(5*p + 6*(1-p)) < p := by
  rw [div_lt_iff₀ (by linarith : 0 < 5*p + 6*(1-p))]
  nlinarith

end KitBraid
