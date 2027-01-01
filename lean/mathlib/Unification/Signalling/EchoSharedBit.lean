import Unification.Signalling.EchoHybrid

/-! A record used as the initial phase, with or without a second copy. -/
namespace Unification.Signalling.EchoSharedBit
open Lean.Grind Std

theorem recover (old odd : Bool) : (old ^^ (old ^^ odd)) = odd := by
  cases old <;> cases odd <;> decide

theorem collision (old odd : Bool) :
    (old ^^ odd) = ((!old) ^^ (!odd)) := by
  cases old <;> cases odd <;> decide

-- With the record, any shared-bit action can be used at the same inputs.
theorem emulate (f : Bool → Bool → Bool) (old odd u : Bool) :
    (fun r p flag => f (r ^^ p) flag) old (old ^^ (old ^^ odd)) u =
      f (old ^^ odd) u := by rw [recover]

-- Resource losses split by the two histories sharing a reading.
-- A second copy is useful precisely when strict preferences conflict.
theorem pooling (a b c d : Nat) :
    min a b + min c d < min (a+c) (b+d) ↔
      (a < b ∧ d < c) ∨ (b < a ∧ c < d) := by omega

theorem cheaper (a b c : Nat) (h : a+b ≤ 2*c) : min a b ≤ c := by omega

variable {R : Type} [CommRing R]

def blend (a b c x : R) := a*(1-x)^2 + 2*b*x*(1-x) + c*x^2

-- The two halves, with the coefficients scaled by four.
theorem subdivide (a b c x : R) :
    4*a*(2-x)^2 + 8*b*x*(2-x) + 4*c*x^2 =
      4*blend (4*a) (2*(a+b)) (a+2*b+c) x ∧
    4*a*(1-x)^2 + 8*b*(1+x)*(1-x) + 4*c*(1+x)^2 =
      4*blend (a+2*b+c) (2*(b+c)) (4*c) x := by
  unfold blend
  constructor <;> grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem envelope (a b c x k : R) (lo : 0 ≤ x) (hi : x ≤ 1)
    (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ k) :
    blend a b c x ≤ k := by
  have l := OrderedRing.mul_nonneg (show 0 ≤ 1-x by grind) (show 0 ≤ 1-x by grind)
  have m := OrderedRing.mul_nonneg lo (show 0 ≤ 1-x by grind)
  have r := OrderedRing.mul_nonneg lo lo
  have p := OrderedRing.mul_nonneg (show 0 ≤ k-a by grind) l
  have q := OrderedRing.mul_nonneg (show 0 ≤ k-b by grind) m
  have t := OrderedRing.mul_nonneg (show 0 ≤ k-c by grind) r
  unfold blend
  grind

end Unification.Signalling.EchoSharedBit
