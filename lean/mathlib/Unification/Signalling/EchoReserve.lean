import Unification.Signalling.EchoRebound

/-! Finite reserves for the balanced two-transfer exchange. -/
namespace Unification.Signalling.EchoReserve
open Lean.Grind Std

theorem fixed_misses (route out : Bool) :
    (if route == out then 0 else 1 : Nat) + (if route == !out then 0 else 1) = 1 := by
  cases route <;> cases out <;> decide

-- One bit recording the first outcome suffices when the initial action is known.
theorem outcome (route out : Bool) :
    (if route == out then !route else route) = !out := by
  cases route <;> cases out <;> decide

theorem safe (b L F : Nat) (h : 1 ≤ F) :
    2*L+F ≤ b+(L+1) ↔ L+F-1 ≤ b := by omega

theorem bad_run (b C T n : Nat) (cap : b ≤ C) (drain : C < n*T) :
    ¬ n*T ≤ b := by omega

variable {R : Type} [CommRing R]

-- Twice the expected change before clipping, with replenishment L+1.
theorem drift (L F e : R) :
    (1-e)*(L+1-F)+(1-F)+e*(1-F-L) = 2+(1-2*e)*L-2*F := by grind

-- At minimum capacity the successful branch stays full.
theorem deficit (F e T : R) :
    (1-e)*T+(T+1-F)+e*0 = 2*T-((F-1)+e*T) := by grind

-- Reader occupancy a, mean balance b, and twice the expected deficit d.
variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem mixture (a idle d : R) (ha : a ≤ 1) (h : idle ≤ 1) :
    2*((1-a)*idle)-a*d ≤ 2*(1-a)-d*a := by
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-a by grind) (show 0 ≤ 1-idle by grind)
  grind

theorem occupancy (a b next d : R)
    (h : 2*(next-b) ≤ 2*(1-a)-d*a) :
    (2+d)*a ≤ 2+2*(b-next) := by grind

theorem extend (a b first last d n total : R)
    (prior : (2+d)*total ≤ 2*n+2*(first-b))
    (step : (2+d)*a ≤ 2+2*(b-last)) :
    (2+d)*(total+a) ≤ 2*(n+1)+2*(first-last) := by grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem attained (a b next d : R)
    (h : 2*(next-b) = 2*(1-a)-d*a) :
    (2+d)*a = 2+2*(b-next) := by grind

end Unification.Signalling.EchoReserve
