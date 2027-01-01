import Mathlib

/-! Parts of CLOCK_RAY_YIELD.md. Assumptions connecting the rotor motion
to the sign law and independent rows are given in the note. -/
namespace RayYield
noncomputable section

theorem moment :
    (∫ x in (0 : ℝ)..1, (1-2*x)^2) = 1/3 := by
  let g : ℝ → ℝ := fun x => x-2*x^2+(4/3)*x^3
  have h (x : ℝ) : HasDerivAt g ((1-2*x)^2) x := by
    unfold g
    convert ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 2).const_mul 2)).add
      (((hasDerivAt_id' x).pow 3).const_mul (4/3)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g) (fun x _ => h x)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [g]

def ready (r : ℝ) := (1+r)/4
def total (p : ℝ) := (12*p-3*p^2+p^3)/16

theorem conditionalGate (a b : ℝ) :
    (1+a)/2 * ((1+b)/2) = (1+a+b+a*b)/4 := by ring

theorem meanGate (r : ℝ) :
    (1+0+0+r)/4 = ready r := by unfold ready; ring

/-- Directed edge i succeeds when its own gate is ready and the two
addresses match. The three addresses are uniform among four values. -/
def sameEdges (n : ℕ) : Nat :=
  let a := n % 4
  let b := n / 4 % 4
  let c := n / 16
  (if a = b then 1 else 0) + (if b = c then 1 else 0) + (if c = a then 1 else 0)

def count (k : ℕ) := ((List.range 64).filter (fun n => sameEdges n == k)).length

theorem histogram : (count 0, count 1, count 2, count 3) = (24,36,0,4) := by
  decide +kernel

theorem addressAverage (p : ℝ) :
    (36*p+4*(1-(1-p)^3))/64 = total p := by unfold total; ring

theorem increasing {x y : ℝ} (h : x < y) (hx : 0 ≤ x) (hy : y ≤ 1) :
    total x < total y := by
  have a : 0 < 12-3*(x+y)+(x^2+x*y+y^2) := by
    nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg hx (hx.trans h.le)]
  have e : total y - total x =
      (y-x)*(12-3*(x+y)+(x^2+x*y+y^2))/16 := by unfold total; ring
  exact sub_pos.mp (e.symm ▸ div_pos (mul_pos (sub_pos.mpr h) a) (by norm_num) :
    0 < total y - total x)

theorem signs :
    total (ready (1/3)) = 25/108 ∧ total (ready 0) = 181/1024 ∧
    total (ready (-1/3)) = 415/3456 := by norm_num [total,ready]

theorem fairPenalty (r : ℝ) :
    (total (ready r) + total (ready (-r)))/2 =
      total (ready 0) - 9*r^2/1024 := by unfold total ready; ring

theorem deficit :
    (total (ready (1/3)) + total (ready (-1/3)))/2 =
      total (ready 0) - 1/1024 := by norm_num [total,ready]

def mixed (p : ℝ) := p*total (ready (1/3)) + (1-p)*total (ready (-1/3))

theorem selection (p : ℝ) :
    total (ready 0) < mixed p ↔ 1567/3080 < p := by
  unfold mixed total ready
  constructor <;> intro h <;> linarith

theorem firstFilter :
    total (ready (1/3)) / (total (ready (1/3)) + total (ready (-1/3))) =
      160/243 ∧ total (ready 0) < mixed (160/243) := by
  norm_num [mixed, total, ready]

theorem claimDifference (a b both : ℝ) :
    (a-both/2)-(b-both/2) = a-b := by ring

theorem oneSiteCost (cost : ℝ) :
    total (ready 0) < total (ready (1/3)) - cost ↔ cost < 1513/27648 := by
  unfold total ready
  constructor <;> intro h <;> linarith

/-- No post-selection change in any proper marginal when both sign
classes already agree on it and the new sampling is independent. -/
theorem commonMarginal (p x : ℝ) : p*x+(1-p)*x = x := by ring

theorem survivorGain (p a b : ℝ) (hp : 0 < p) (hq : p < 1)
    (hb : 0 < b) (h : b < a) :
    p < p*a/(p*a+(1-p)*b) := by
  have pos := add_pos (mul_pos hp (hb.trans h)) (mul_pos (sub_pos.mpr hq) hb)
  rw [lt_div_iff₀ pos]
  linarith [mul_pos (mul_pos hp (sub_pos.mpr hq)) (sub_pos.mpr h)]

theorem repeatTest :
    (total (ready (1/3))^2 + total (ready (-1/3))^2)/2 >
      total (ready 0)^2 := by norm_num [total,ready]

def twice (r : ℝ) := (total (ready r)^2 + total (ready (-r))^2)/2

theorem spreadGain (r : ℝ) :
    twice r - total (ready 0)^2 = r^2*(25983+423*r^2+r^4)/1048576 := by
  unfold twice total ready
  ring

theorem strictGain {r : ℝ} (h : r ≠ 0) : total (ready 0)^2 < twice r := by
  have a := sq_pos_of_ne_zero h
  have b : 0 < 25983+423*r^2+r^4 := by positivity
  apply sub_pos.mp
  rw [spreadGain]
  exact div_pos (mul_pos a b) (by norm_num)

theorem freshness (u : ℝ) :
    (1-u)*total (ready 0)+u*total (ready 0)^2 <
      (1-u)*mixed (1/2)+u*twice (1/3) ↔ 746496/2854927 < u := by
  unfold mixed twice total ready
  constructor <;> intro h <;> linarith

end
end RayYield
