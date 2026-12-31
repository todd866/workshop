import Unification.Signalling.CycleInheritance

/-! Rearrange coordinates into two nonempty blocks. A donor supplies
the first and the recipient keeps the second. -/
namespace Unification.Signalling.CycleExchange
open CycleInheritance

/-- Pair donors by toggling a copied and a discarded coordinate.
The two remaining block parities and the retained recipient parity
are arbitrary. The donor class stays fixed, but the child class flips. -/
theorem pair (a b x y r : Bool) :
    xor (xor (!a) x) (xor (!b) y) = xor (xor a x) (xor b y) ∧
    xor (xor (!a) x) r = !(xor (xor a x) r) ∧
    (!(!a), !(!b)) = (a,b) := by
  revert a b x y r
  decide +kernel

def effective (q e : Rat) := (1-e)*q + e/2

theorem exchange (q e p : Rat) :
    (1-e)*offspring q p + e*weight p/2 = offspring (effective q e) p := by
  unfold offspring effective weight
  grind

theorem cutoff (q e : Rat) :
    effective q e < critical ↔ e*(1-2*q) < 2*(critical-q) := by
  unfold effective
  grind

/-- Free assembly from independent donors restores equal shares.
Intact groups retain a fraction 1-c of each harvest after maintenance. -/
def mixed := weight (1/2)

theorem premium (c : Rat) : mixed < 1-c ↔ c < z/2 := by
  unfold mixed weight
  grind

/-- Relative size of an initially balanced intact lineage versus a
fully mixed lineage, for the two relative growth factors r and s. -/
def relative (r s : Rat) (n : Nat) := (r^n + s^n)/2

theorem first (c r s : Rat) (a : r*mixed = 1-c)
    (b : s*mixed = (1-c)*(1-z)) :
    relative r s 1 = 1-c := by
  unfold mixed weight z at *
  unfold relative
  simp only [Rat.pow_one]
  grind

theorem later (r s : Rat) (n : Nat) (a : 1 ≤ r) (b : 0 ≤ s) :
    (1+(n : Rat)*(r-1))/2 ≤ relative r s n := by
  have bound (k : Nat) : 1+(k : Rat)*(r-1) ≤ r^k := by
    induction k with
    | zero => simp; grind
    | succ k ih =>
      have t := Rat.mul_nonneg (show 0 ≤ (k : Rat) by grind)
        (Rat.mul_nonneg (show 0 ≤ r-1 by grind) (show 0 ≤ r-1 by grind))
      have u := Rat.mul_le_mul_of_nonneg_left ih (show 0 ≤ r by grind)
      rw [Rat.pow_succ, Rat.natCast_add]
      grind
  have := bound n
  have := Rat.pow_nonneg (n := n) b
  unfold relative
  grind

theorem never (r s : Rat) (n : Nat) (a : 0 ≤ r) (b : r ≤ 1)
    (d : 0 ≤ s) (f : s ≤ 1) : relative r s n ≤ 1 := by
  have small (x : Rat) (l : 0 ≤ x) (u : x ≤ 1) : x^n ≤ 1 := by
    induction n with
    | zero => simp
    | succ k ih =>
      have := Rat.mul_le_mul_of_nonneg_left ih l
      rw [Rat.pow_succ]
      grind
  have := small r a b
  have := small s d f
  unfold relative
  grind

theorem joint (p : Nat → Rat) (q e : Rat) (l : 0 ≤ q) (u : q ≤ 1/2)
    (a : 0 ≤ e) (b : e ≤ 1) (seed : p 0 = 1/2) (valid : ∀ n, 0 ≤ p n)
    (run : ∀ n, p (n+1)*weight (p n) =
      (1-e)*offspring q (p n) + e*weight (p n)/2)
    (N : Nat) (long : effective q e < critical →
       cut < 1/2 + (N : Rat)*drift (effective q e) cut) :
    cut < p N ↔ e*(1-2*q) < 2*(critical-q) := by
  have h : 0 ≤ 1-e := by grind
  have lo : 0 ≤ effective q e := by
    have := Rat.mul_nonneg h l
    unfold effective
    grind
  have hi : effective q e ≤ 1/2 := by
    have := Rat.mul_nonneg h (show 0 ≤ 1/2-q by grind)
    unfold effective
    grind
  rw [← cutoff]
  exact crossing p _ lo hi seed valid (fun n => (run n).trans (exchange q e (p n))) N long

#print axioms joint
#print axioms later
end Unification.Signalling.CycleExchange
