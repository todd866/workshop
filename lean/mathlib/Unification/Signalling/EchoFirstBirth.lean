import Unification.Signalling.EchoLinkage

/-! Finite populations before the first combined birth.
All probabilities and expectations for a finite time window can be
expressed with a single common denominator. -/
namespace Unification.Signalling.EchoFirstBirth
open EchoLinkage

theorem resident : baseline = 14213579276288 := by decide

-- Ordered pairs of distinct children. Each of the other N-2 children
-- must avoid the double type. The kernel check supplies the event counts.
def remaining (n x y safe : Nat) := (n+2)*(n+1)*x*y*safe^n

-- m is the current pair count times the kernel denominator.
-- k is the unnormalised expected next pair count on no-hit outcomes.
-- h is the mass hitting for the first time.
def certificate (lo hi m k h : Int) : Prop :=
  1000*k ≤ 991*m ∧ lo*m-lo*k ≤ 1000000000*h ∧
    1000000000*h ≤ hi*m-hi*k

variable {lo hi : Int}

theorem add (m k h a b c : Int)
    (i : certificate lo hi m k h) (j : certificate lo hi a b c) :
    certificate lo hi (m+a) (k+b) (h+c) := by
  simp only [certificate, Int.mul_add] at *
  omega

theorem scale (m k h : Int) (w : Nat) (i : certificate lo hi m k h) :
    certificate lo hi (w*m) (w*k) (w*h) := by
  induction w with
  | zero => simp [certificate]
  | succ w ih =>
    simpa only [Int.natCast_succ, Int.add_mul, Int.one_mul] using
      add _ _ _ _ _ _ ih i

-- v counts pairs on surviving paths only. p accumulates first hits.
theorem telescope (v p : Nat → Int) (n : Nat)
    (step : ∀ t < n, certificate lo hi (v t) (v (t+1)) (p (t+1)-p t)) :
    lo*v 0-lo*v n ≤ 1000000000*(p n-p 0) ∧
    1000000000*(p n-p 0) ≤ hi*v 0-hi*v n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have prev := ih (fun t ht => step t (by omega))
    have last := step n (by omega)
    unfold certificate at last
    omega

theorem decay (v p : Nat → Int) (n : Nat)
    (step : ∀ t < n, certificate lo hi (v t) (v (t+1)) (p (t+1)-p t)) :
    1000^n * v n ≤ 991^n * v 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun t ht => step t (by omega))
    have last := (step n (by omega)).1
    have pos : (0:Int) ≤ 1000^n := Int.pow_nonneg (by decide)
    have a := Int.mul_le_mul_of_nonneg_left last pos
    have b := Int.mul_le_mul_of_nonneg_left prev (show (0:Int) ≤ 991 by decide)
    rw [Int.pow_succ, Int.pow_succ, Int.mul_assoc, Int.mul_comm (991^n) 991,
        Int.mul_assoc]
    rw [Int.mul_left_comm (1000^n) 991] at a
    exact Int.le_trans a b

end Unification.Signalling.EchoFirstBirth
