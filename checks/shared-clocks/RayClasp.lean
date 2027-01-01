import Mathlib

/-! RayClasp. The state reduction and probabilistic interpretation are written. -/
namespace RayClasp
def check (v : List ℚ) (r : ℚ) : Bool :=
  match v with
  | [x,y,a,b,c,d,e] =>
    let h : ℚ := 1/100000
    (h*x == 24*(y-x)) &&
    (h*y == r*(x-y)+8*(a-y)+4*(b-y)) &&
    (h*a == 2*r*(y-a)+(c-a)+4*(d-a)) &&
    (h*b == 2*r*(y-b)+4*(d-b)) &&
    (h*c == 3*r*(a-c)) &&
    (h*d == r*(2*(a-d)+(b-d))+(e-d)) &&
    (h*(e-1) == 4*r*(d-e)) && decide (99/100 < x)
  | _ => false

theorem certificate : check (([
    909765889095421132800000000000000000000,
    909766268164541589225472000000000000000,
    909509327974055742193788354560000000000,
    910282423053729866629244354560000000000,
    906415429973080959186432000000000000000,
    910284950788541987417486988390886400000,
    910295570994850443746770967852071733864
  ] : List ℚ).map (· / 914444089084091197373325444877592774489)) (1/1024) = true := by
  decide +kernel

theorem stuck : (8/12 : ℝ)*(1/5) = 2/15 ∧ (13/15 : ℝ) < 87/100 := by norm_num

theorem high : (39/100 : ℝ)*(24/25)*(99/100)^6 > 351/1000 := by norm_num

theorem guard {x : ℝ} (h : x ≤ 19/20) (l : 0 ≤ x) :
    0 ≤ 649/1000+351/1000*x^3 ∧ 649/1000+351/1000*x^3 ≤ 19/20 := by
  constructor
  · positivity
  · linarith [pow_le_pow_left₀ l h 3]

theorem low :
    (41/100 : ℝ)*(87/100)^6*(1+201/100) < 9/10 ∧
    (87/100 : ℝ)^6*(6+201/100) < 9/10*6 := by norm_num

theorem openControl : (1/27 - 1/1000 : ℝ)*(99/100)^3*(1/20) > 17/10000 := by norm_num

end RayClasp
