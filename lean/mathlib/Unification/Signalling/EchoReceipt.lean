import Unification.Signalling.EchoReserve

/-! Which transaction outcome should leave a fading mark? -/
namespace Unification.Signalling.EchoReceipt
open Lean.Grind Std

-- The first argument is whether the initial route matched.
-- The action is whether to change routes on the return.
def misses (matched change : Bool) : Nat :=
  (if matched then 0 else 1) + (if matched == change then 0 else 1)

theorem routes (route out change : Bool) :
    misses (route == out) change =
      (if route == out then 0 else 1) +
      (if (if change then !route else route) == !out then 0 else 1) := by
  cases route <;> cases out <;> cases change <;> decide

def feasible (writeMatch writeMiss blank marked : Bool) (b L c : Nat) : Prop :=
  ∀ matched survives : Bool,
    let written := if matched then writeMatch else writeMiss
    let change := if written && survives then marked else blank
    L * misses matched change + (if written then c else 0) ≤ b + (L+1)

theorem mark_match (b L c : Nat) :
    feasible true false false true b L c ↔ c-1 ≤ b := by
  unfold feasible
  simp [Bool.forall_bool, misses]
  omega

theorem mark_miss (b L c : Nat) :
    feasible false true true false b L c ↔ L+c-1 ≤ b := by
  unfold feasible
  simp [Bool.forall_bool, misses]
  omega

theorem unique_safe (b L c : Nat) (low : c-1 ≤ b) (high : b < L+c-1)
    (a d z o : Bool) (distinct : a ≠ d) (marked : o = a) (blank : z = d) :
    feasible a d z o b L c ↔ a = true := by
  subst o
  subst z
  cases a <;> cases d <;> simp_all [mark_match, mark_miss] <;> omega

variable {R : Type} [CommRing R]
def bit (b : Bool) : R := if b then 1 else 0

-- Expected probability of changing routes with blank action z and mark action o.
def change (p : R) (write z o : Bool) : R :=
  (1-p*bit write)*bit z+p*bit write*bit o

-- Relative to the fixed route, a change saves L on a match and loses L on a miss.
theorem saving (L p c : R) (a b z o : Bool) :
    L*change p a z o - L*change p b z o - c*(bit a+bit b) =
    L*p*(bit a-bit b)*(bit o-bit z)-c*(bit a+bit b) := by
  unfold change
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

-- g is the benefit of a retained mark weighted by survival.
theorem profitable (g c : R) (hg : 0 ≤ g) (hc : 0 < c) (a b z o : Bool) :
    0 < g*(bit a-bit b)*(bit o-bit z)-c*(bit a+bit b) ↔
    c < g ∧ a ≠ b ∧ o = a ∧ z = b := by
  cases a <;> cases b <;> cases z <;> cases o <;> simp [bit] <;> grind

theorem delay (L p q c : R) (h : 0 ≤ L*p) (u : q ≤ 1) (lost : L*p ≤ c) :
    L*(p*q) ≤ c := by
  have := OrderedRing.mul_nonneg h (show 0 ≤ 1-q by grind)
  grind

end Unification.Signalling.EchoReceipt
