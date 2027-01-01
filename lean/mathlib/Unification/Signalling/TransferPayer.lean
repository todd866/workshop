import Unification.Signalling.TransferBond

/-! A payer's outside option when only spare half-units can fund contact. -/
namespace Unification.Signalling.TransferPayer
open TransferPrecharge Time

theorem inference (i j : Time) (a b c : Bool) :
    4 < income i j a b c →
    (income i j a b c = 5 ∧ income j i a b c = 3) ∨
    (income i j a b c = 6 ∧ income j i a b c = 2) := by
  cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> decide

-- Profiles released by declining a bond add one early endpoint
-- for one other, preserving the two released-pool inequalities.
theorem released (e m l a b : Nat) (hm : m ≤ 2*e) (hl : l ≤ e) :
    m+a ≤ 2*(e+a+b) ∧ l+b ≤ e+a+b ∧ (e+a+b)+(m+a)+(l+b) ≤ 4*(e+a+b) := by
  omega

-- For p=x/s, multiply the gross private gains by 4s times pool size
-- and divide by the positive flip probability.
def five (s x e l : Int) := (3*s-x)*e - 2*x*l
def six (s x e m : Int) := (3*s+x)*e + 2*x*m

theorem order (s x e m l : Int) :
    six s x e m - five s x e l = 2*x*(e+m+l) := by
  unfold six five
  grind

theorem floorGain (s x e m l : Int) (hx : 0 ≤ x) (hs : x ≤ s)
    (hm : m ≤ 2*e) (hl : l ≤ e) :
    3*(s-x)*(e+m+l) ≤ 4*five s x e l := by
  have h := Int.mul_nonneg (show 0 ≤ 3*(s-x) by omega) (show 0 ≤ 3*e-m-l by omega)
  have j := Int.mul_nonneg (show 0 ≤ 8*x by omega) (show 0 ≤ e-l by omega)
  have eq : 4*five s x e l = 3*(s-x)*(e+m+l) + 3*(s-x)*(3*e-m-l) + 8*x*(e-l) := by
    unfold five
    grind
  omega

-- Uniform independent initial schedules, flip probability 1/4.
-- Ordered pair and path weights have denominator 9*64.
def grouped (t : Time) (bucket : Nat) (i j : Time) (a b c : Bool) :=
  let top := max (income i j a b c) (income j i a b c)
  if bucket = 0 ∨ bucket = top then count i j t a b c else 0

def block (t : Time) (bucket : Nat) (i j : Time) :=
  let g := grouped t bucket i j
  27*g false false false + 9*(g true false false + g false true false + g false false true)
  + 3*(g true true false + g true false true + g false true true) + g true true true

def endpoints (t : Time) (bucket : Nat) :=
  let row := fun i => block t bucket i early + block t bucket i middle + block t bucket i late
  row early + row middle + row late

theorem totals : (endpoints early 0, endpoints middle 0, endpoints late 0) = (740,276,136) ∧
    (endpoints early 5, endpoints middle 5, endpoints late 5) = (92,92,0) ∧
    (endpoints early 6, endpoints middle 6, endpoints late 6) = (36,0,36) := by decide

-- Twice focal intake grouped by number of flips (unweighted paths).
def focal (j : Time) :=
  let g := income early j
  (g false false false,
    g true false false + g false true false + g false false true,
    g true true false + g true false true + g false true true,
    g true true true)

theorem focalCounts :
    focal early = (4,9,8,3) ∧ focal middle = (4,10,11,5) ∧
    focal late = (4,11,11,4) := by decide

-- q/n of five earners and r/n of six earners retain. At price 25/256,
-- subtract 25 times released mass from the numerator scaled by 256.
def mass (n q r : Int) := 1152*n-184*q-72*r
def margin (n q r : Int) :=
  8*five 2 1 (740*n-92*q-36*r) (136*n-36*r) - 25*mass n q r

theorem bestSix (n q r : Int) (hn : 0 < n) (_hq : 0 ≤ q) (hr : 0 ≤ r)
    (qmax : q ≤ n) (rmax : r ≤ n) :
    0 < mass n q r ∧ 0 < margin n q r + 16*mass n q r := by
  unfold margin five mass
  omega

theorem tipping (n q : Int) :
    margin n q n = 40*(23*q-11*n) := by
  unfold margin five mass
  omega

end Unification.Signalling.TransferPayer
