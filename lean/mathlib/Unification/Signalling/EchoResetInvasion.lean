import Unification.Signalling.EchoEventReset

/-! A one-entry mutation from the resident copier. Integer weights use
a common denominator. The exact checker derives the two affine maps. -/
namespace Unification.Signalling.EchoResetInvasion

structure Law where
  a : Int
  b : Int
  d : Int

def inside (v : Law) : Prop :=
  0 < v.d ∧ 50*v.d ≤ 100*v.a ∧ 100*v.a ≤ 51*v.d ∧
  41*v.d ≤ 100*v.b ∧ 100*v.b ≤ 47*v.d

def start : Law := ⟨0,0,1⟩

def step (fast : Bool) (v : Law) : Law :=
  if fast then
    ⟨262711*v.d - 1134*v.a + 567*v.b,
     229321*v.d + 1134*v.a + 31689*v.b, 524288*v.d⟩
  else
    ⟨16447*v.d - 126*v.a + 63*v.b,
     13633*v.d + 126*v.a + 2625*v.b, 32768*v.d⟩

def law (fast : Bool) : Nat → Law
  | 0 => start
  | n+1 => step fast (law fast n)

theorem closed (f : Bool) (v : Law) (h : inside v) : inside (step f v) := by
  cases f <;> simp [inside, step] at * <;> omega

theorem after_write (f : Bool) (n : Nat) : inside (law f (n+1)) := by
  induction n with
  | zero => cases f <;> simp [inside, law, step, start]
  | succ n ih => exact closed f _ ih

-- Positive multiples of the resident error minus mutant error.
def gap (f : Bool) (v : Law) : Int :=
  if f then 80814*v.a - 84855*v.b else 5022*v.a - 7911*v.b

theorem first (f : Bool) : gap f (law f 0) = 0 := by cases f <;> decide

theorem opposite (n : Nat) :
    0 < gap true (law true (n+1)) ∧ gap false (law false (n+1)) < 0 := by
  have h := after_write true n
  have k := after_write false n
  simp [inside, gap] at *
  omega

-- For up/down odds a:b in a fresh pair contest, the one-founder
-- fixation probability in n+1 sites has numerator a^n.
def denom (a b : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => a^(n+1) + b * denom a b n

theorem above (a b n : Nat) (h : b < a) :
    denom a b (n+1) < (n+2)*a^(n+1) := by
  induction n with
  | zero => simp [denom]; omega
  | succ n ih =>
    have hh := Nat.mul_lt_mul_of_pos_left ih (show 0 < a by omega)
    have le := Nat.mul_le_mul_right (denom a b (n+1)) (Nat.le_of_lt h)
    rw [denom, Nat.succ_mul, Nat.pow_succ a (n+1)]
    rw [Nat.mul_comm (a^(n+1)) a, Nat.mul_left_comm (n+2) a]
    omega

theorem below (a b n : Nat) (h : a < b) :
    (n+2)*a^(n+1) < denom a b (n+1) := by
  induction n with
  | zero => simp [denom]; omega
  | succ n ih =>
    have hh := Nat.mul_lt_mul_of_pos_left ih (show 0 < b by omega)
    have le := Nat.mul_le_mul_right ((n+2)*a^(n+1)) (Nat.le_of_lt h)
    rw [denom, Nat.succ_mul, Nat.pow_succ a (n+1)]
    rw [Nat.mul_comm (a^(n+1)) a, Nat.mul_left_comm (n+2) a]
    omega

end Unification.Signalling.EchoResetInvasion
