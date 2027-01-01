import Unification.Signalling.EchoPhaseWindow

/-! Equal-cost phase choices and an unfunded fair draw. -/
namespace Unification.Signalling.EchoPhaseChoice
open EchoThreeWay Lean.Grind Std

def base : Int := 3 * 16 * 524288 * 2^44
def fee : Int := 16 * 524288 * 900000000
def span : Int := 3 * (value true 21 - value false 21)
def edge : Int := 3 * (value true 21 - value true 9) - fee

set_option maxHeartbeats 4000000 in
theorem bounds :
    (List.range 32).all (fun i => [false,true].all fun b =>
      decide (base + 3*value b i - fee > span ∧
        (i ≠ 21 → 3*value b i ≤ 3*value false 9))) = true ∧
    value false 21 + value true 21 < 2*value false 9 ∧
    value false 9 = value true 9 ∧
    0 < edge ∧ 2*edge < span := by decide

theorem cutoff (x d : Int) :
    19483101075*d > 410562432000*x ↔
      259774681*d > 5474165760*x := by omega

theorem crossing :
    edge * 5474165760 = span * 259774681 ∧
    edge = 19483101075 * 16 * 524288 / 100 ∧
    span = 4105624320 * 16 * 524288 ∧
    (span-2*fee)*356391 = span*200141 ∧
    (span-2*edge-2*fee)*2477308199 = (span-2*edge)*1277308199 ∧
    4*fee < span-2*edge := by decide

/-- Extra hardware cost in quarter-score units, at exact phase. -/
theorem cost_thresholds (k : Int) :
    (4*1094831010+3 > 4*900000000+k ↔ k < 779324043) ∧
    (4*900000000+k < 4105624320 ↔ k < 505624320) := by omega

theorem cost_order :
    4*(edge+fee) = 4379324043*16*524288 ∧
    4*fee < span ∧ span < 4*(edge+fee) := by decide

/-- Reverse the background Z bit while leaving the parity route unchanged. -/
def reversed (s : Bool) (j : Nat) : Nat :=
  if j<4 then EchoPhaseWindow.output s j else EchoPhaseWindow.output s j ^^^ 4

def flipRule (i : Nat) : Nat :=
  if bit i 2 = 0 then i else i%8 + 8*bit i 4 + 16*bit i 3

set_option maxHeartbeats 4000000 in
theorem reversal :
    (List.range 16).all (fun j => [false,true].all fun s =>
      reversed s j == (EchoPhaseWindow.output (!s) j ^^^ 4)) = true ∧
    (List.range 32).all (fun i =>
      (charge (flipRule i) == charge i) && (flipRule (flipRule i) == i) &&
      (List.range 8).all (fun j =>
        bit (flipRule i) (3+latch (flipRule i) (j ^^^ 4)) == bit i (3+latch i j))) = true ∧
    flipRule 21 = 13 := by decide

/-- Twice the sign-one probability, averaged against all three partner classes. -/
theorem contest {R : Type} [CommRing R] (p q e : R) :
    (1-p-q)*(2*(1-e)) + p*(2*(1-e)) + q =
    2*(1-e)-(1-2*e)*q := by grind

theorem passive {R : Type} [CommRing R] (p q e : R) :
    (1-p-q) + p*(2*(1-e)) + q*(2*e) =
    1+(1-2*e)*(p-q) := by grind

theorem gap {R : Type} [CommRing R] (p q e s c : R) :
    s*(2*(1-e)-(1-2*e)*q)-2*c-s*(1+(1-2*e)*(p-q)) =
    s*(1-2*e)*(1-p)-2*c := by grind

/-- Clear denominators in the passive-to-paying ratio update. -/
theorem tracking {R : Type} [CommRing R] (h b p r u : R)
    (hp : p*(1+h+b) = 1) :
    h*(p*(1+u)-r) = h*p*(1+u-r*(1+b)-r*h) := by grind

end Unification.Signalling.EchoPhaseChoice
