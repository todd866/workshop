import Unification.Signalling.CaptureBond

/-! Each attempt costs one and succeeds independently with probability
one half. Continuing after a failed attempt is optional. -/
namespace Unification.Signalling.BondBudget
open CycleInheritance CycleExchange CaptureBond

inductive Plan where
  | stop
  | attempt (hit miss : Plan)

def cost : Plan → Rat
  | .stop => 0
  | .attempt x y => 1+(cost x+cost y)/2

/-- Probability of getting at least k more successes. -/
def reach : Plan → Nat → Rat
  | .stop, k => if k=0 then 1 else 0
  | .attempt x y, k => (reach x (k-1)+reach y k)/2

theorem bounds (t : Plan) (k : Nat) : 0 ≤ cost t ∧ 0 ≤ reach t k ∧ reach t k ≤ 1 := by
  induction t generalizing k with
  | stop => simp only [cost, reach]; split <;> grind
  | attempt x y hx hy =>
    have := hx (k-1)
    have := hy k
    rw [cost, reach]
    grind

theorem attempts (t : Plan) (k : Nat) : 2*(k : Rat)*reach t k ≤ cost t := by
  induction t generalizing k with
  | stop => cases k <;> simp [cost, reach] <;> grind
  | attempt x y hx hy =>
    cases k with
    | zero => have := (bounds (.attempt x y) 0).1; grind
    | succ k =>
      have := (bounds x k).2.2
      have := hx k
      have := hy (k+1)
      rw [reach, cost, Nat.succ_sub_one, Rat.natCast_add] at *
      grind

private theorem price (w m r c F z : Rat)
    (pays : F*m < (F-c)*w) (b : 0 ≤ (c-6*r)*w)
    (e : F*(w-m) ≤ F*(z*r*w/2)) (v : 0 ≤ r*w) : 12 < F*z := by
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_nonneg (show 0 ≤ 12-F*z by grind) v
  grind

/-- Even a policy that wastes some successes must pay for at least
three distinct links whenever the group stays connected. -/
theorem floor (t : Plan) (p r F : Rat) (link : r ≤ reach t 3)
    (hr : 0 ≤ r) (hp : 0 ≤ p) (u : p ≤ 1)
    (fixed : localStep r p = p)
    (pays : F*mixed < (F-cost t)*weight p) (pos : 0 ≤ F) :
    12 < F*z := by
  have a := attempts t 3
  have w : 0 ≤ weight p := by unfold weight z; grind
  have b := Rat.mul_nonneg (show 0 ≤ cost t-6*r by grind) w
  have d := Rat.mul_nonneg hr (show 0 ≤ (1-p)*(1-z) by unfold z; grind)
  have cap : p-1/2 ≤ r*weight p/2 := by
    unfold localStep at fixed
    unfold weight
    grind
  have excess : weight p-mixed ≤ z*r*weight p/2 := by
    have := Rat.mul_le_mul_of_nonneg_left cap (show 0 ≤ z by decide +kernel)
    unfold mixed weight at *
    grind
  have e := Rat.mul_le_mul_of_nonneg_left excess pos
  exact price _ _ _ _ _ _ pays b e (Rat.mul_nonneg hr w)

def connected (a b c d : Rat) := a*b*c+a*b*d+a*c*d+b*c*d-3*a*b*c*d

/-- If two links fail with probabilities x and y, move one attempt
from the second to the first. The remaining two have success a,b. -/
theorem transfer (a b x y : Rat) :
    connected a b (1-x/2) (1-2*y) - connected a b (1-x) (1-y) =
    (a*(1-b)+b*(1-a))*(x/2-y) := by
  unfold connected
  grind

def retry : Nat → Nat → Plan
  | 0, _ => .stop
  | _+1, 0 => .stop
  | n+1, k+1 => .attempt (retry n k) (retry n (k+1))

def target : Rat := 350817904131/350995184131

theorem feasible :
    localStep (reach (retry 23 3) 3) target = target ∧
    184*mixed < (184-cost (retry 23 3))*weight target ∧
    183*z < 12 := by decide +kernel

#print axioms floor
#print axioms feasible
end Unification.Signalling.BondBudget
