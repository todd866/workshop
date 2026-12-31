import Unification.Signalling.RelativeInput

/-! Contact retention from a sum port. Rational population fractions
and deterministic incremental receipts, with no rounding to individuals. -/
namespace Unification.Signalling.PaidContact

/-- Twice the sum-port amplitude for two signs. -/
theorem ports (a b : Int) (ha : a*a = 1) (hb : b*b = 1) :
    (a+b)*(a+b)+(a-b)*(a-b) = 4 := by grind

theorem relative_sign (a b d u v c f : Int) (n : Nat) (hd : d*d=1) :
    (RelativeInput.waitTicks (ResonantInput.block (0,0,0) a b d c) n).2.2 *
    (RelativeInput.waitTicks (ResonantInput.block (0,0,0) (a*u) b (d*v) f) (n+1)).2.2 =
    -16*v := by
  rw [RelativeInput.waitTicks]
  have h := RelativeInput.matched a b d u v c f n hd
  simp [ResonantInput.kick]
  grind

/-- Retained matched pairs slip with probability e. Replaced pairs
are fair. The reader does not receive the port outcome. -/
def advance (e q : Rat) : Rat := q*(1-e)+(1-q)/2

def share (e : Rat) : Nat → Rat
  | 0 => 1/2
  | n+1 => advance e (share e n)

/-- Two channels, upkeep two each and one packet spent on contact. -/
def net (q : Rat) : Rat := 2*(6*(q-1/2)-2)-1

theorem operating (q : Rat) : 0 < net q ↔ 11/12 < q := by
  unfold net
  grind

theorem first_bill (q : Rat) : 2/5 < net q ↔ 19/20 < q := by
  unfold net
  grind

theorem no_cross (e t : Rat) (he : e ≤ 1/2) (ht : 1/2 ≤ t)
    (poor : 1/2 ≤ (1/2+e)*t) (n : Nat) : share e n ≤ t := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    rw [share, advance]
    have bound := Rat.mul_le_mul_of_nonneg_left ih (show 0 ≤ 1/2-e by grind)
    grind

/-- A finite deadline. Below the target the share gains at least
the drift at the target per contact. -/
theorem reaches (e t : Rat) (he : 0 ≤ e) (n : Nat)
    (time : t < 1/2 + n*(1/2-(1/2+e)*t)) :
    ∃ k ≤ n, t < share e k := by
  apply Classical.byContradiction
  intro fail
  have low (k : Nat) (hk : k ≤ n) : share e k ≤ t := by
    apply Classical.byContradiction
    intro bad
    exact fail ⟨k,hk,by grind⟩
  have lower (k : Nat) (hk : k ≤ n) :
      1/2 + k*(1/2-(1/2+e)*t) ≤ share e k := by
    induction k with
    | zero => simp [share] <;> grind
    | succ k ih =>
      have prev := ih (by omega)
      have step := Rat.mul_le_mul_of_nonneg_left (low k (by omega))
        (show 0 ≤ 1/2+e by grind)
      rw [share, advance]
      grind
  have upper := low n (by omega)
  have bottom := lower n (by omega)
  grind

theorem holds (e t q : Rat) (he : e ≤ 1/2) (good : (1/2+e)*t < 1/2)
    (above : t ≤ q) : t < advance e q := by
  have bound := Rat.mul_le_mul_of_nonneg_left above (show 0 ≤ 1/2-e by grind)
  unfold advance
  grind

theorem thresholds (e : Rat) :
    ((1/2+e)*(11/12) < 1/2 ↔ e < 1/22) ∧
    ((1/2+e)*(19/20) < 1/2 ↔ e < 1/38) := by grind

theorem both_ports (e : Rat) : 1/2*(1-e)+(1/2)*e = 1/2 := by grind

theorem use_record (e : Rat) : 0 < net (1-e) ↔ e < 1/12 := by
  rw [operating]
  grind

/-- Balance after construction. Each round prepays five and receives
revenue from the post-contact population. -/
def balance (e seed : Rat) : Nat → Rat
  | 0 => seed - 2/5
  | n+1 => balance e seed n + net (share e (n+1))

theorem critical (n : Nat) :
    balance (1/22) (287/30) n = 5+10*(11/12-share (1/22) n) := by
  induction n with
  | zero => rw [balance, share]; grind
  | succ n ih =>
    rw [balance, ih, net, share, advance]
    grind

theorem critical_funded (n : Nat) : 5 ≤ balance (1/22) (287/30) n := by
  rw [critical]
  have := no_cross (1/22) (11/12) (by grind) (by grind) (by grind) n
  grind

theorem critical_loss (n : Nat) : net (share (1/22) n) < 0 := by
  induction n with
  | zero => rw [net, share]; grind
  | succ n ih =>
    unfold net at *
    rw [share, advance]
    have h := Rat.mul_pos (show (0:Rat) < 5/11 by grind)
      (show 0 < 11/12 - share (1/22) n by grind)
    grind

end Unification.Signalling.PaidContact
