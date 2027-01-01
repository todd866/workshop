import Unification.Signalling.TransferWindow

/-! A single initial decision and n repeated uses, with equal prior weights. -/
namespace Unification.Signalling.TransferReplay

-- The selected two responses have receipts measured in sixteenths.
theorem decision (a b : Nat) :
    647*a+651*b ≤ 654*a+636*b ↔ 15*b ≤ 7*a := by omega

-- Units of 2^(-49) whole resources. The immediate loss is 17/16.
def earn (n : Nat) := 649*2^45 + n*22834862823464813
def probe (n : Nat) := 632*2^45 + n*(4*5719954924684001)

theorem crossover (n : Nat) : earn n < probe n ↔ 14 ≤ n := by
  unfold earn probe
  omega

theorem costLimit (cost : Nat) :
    earn 14 + cost < probe 14 ↔ cost < 31261928286530 := by
  unfold earn probe
  omega

-- Exact endpoint checks on each rival imply dominance along the segment.
theorem segment (a b c d n : Nat) (h0 : a ≤ c)
    (h13 : a+13*b ≤ c+13*d) (hn : n ≤ 13) : a+n*b ≤ c+n*d := by
  have p := Nat.mul_le_mul_left (13-n) h0
  have q := Nat.mul_le_mul_left n h13
  rw [Nat.sub_mul, Nat.sub_mul] at p
  have ha := Nat.mul_le_mul_right a hn
  have hc := Nat.mul_le_mul_right c hn
  rw [Nat.mul_add, Nat.mul_add n c, Nat.mul_left_comm n 13 b,
    Nat.mul_left_comm n 13 d] at q
  omega

theorem ray (a b c d n : Nat) (h14 : a+14*b ≤ c+14*d)
    (rate : b ≤ d) (hn : 14 ≤ n) : a+n*b ≤ c+n*d := by
  have h := Nat.mul_le_mul_left (n-14) rate
  rw [Nat.sub_mul, Nat.sub_mul] at h
  have hb := Nat.mul_le_mul_right b hn
  have hd := Nat.mul_le_mul_right d hn
  omega

end Unification.Signalling.TransferReplay
