import Mathlib

namespace ClockMesh

def amplitude (b : Bool) : ℚ := if b then -1 else 1
def work (x y : Bool) := (amplitude x + amplitude y)^2 / 2

theorem ports (x y : Bool) :
    work x y = (if x = y then 2 else 0) ∧ work x y + work x (!y) = 2 := by
  cases x <;> cases y <;> norm_num [work, amplitude]

-- The analytical parity reference is absent from the controller.
theorem copy (x y parity : Bool) :
    let a := xor x parity
    let b := xor y parity
    let next := if work a b = 0 then a else !a
    xor next (!parity) = y := by
  cases x <;> cases y <;> cases parity <;> norm_num [work, amplitude]

theorem hold (x parity : Bool) : xor (!(xor x parity)) (!parity) = x := by
  decide +revert

-- Uniform choice of one of four slots followed by a fair permission.
theorem variance (k : ℚ) (lo : 0 ≤ k) (hi : k ≤ 4) :
    k/16 ≤ k/8 * (1-k/8) := by nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]

theorem edge_balance (x y : Bool) :
    ((if y then (1:ℚ) else 0) - (if x then 1 else 0))/8 +
    ((if x then (1:ℚ) else 0) - (if y then 1 else 0))/8 = 0 := by ring

-- Uniform finite averaging over private coin choices.
theorem potential {ι : Type} (s : Finset ι) (f : ι → ℚ) (n x : ℚ)
    (h : ∑ i ∈ s, f i = s.card * x) :
    ∑ i ∈ s, (f i * (n - f i) + (f i - x)^2) = s.card * (x*(n-x)) := by
  have ha : ∀ i, f i * (n - f i) + (f i - x)^2 = (n-2*x)*f i + x^2 :=
    fun _ => by ring
  simp_rw [ha]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h, Finset.sum_const, nsmul_eq_mul]
  ring

theorem telescope (v m : ℕ → ℚ) (step : ∀ i, v (i+1) + m i / 8 ≤ v i)
    (t : ℕ) : v t + (∑ i ∈ Finset.range t, m i)/8 ≤ v 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    linarith [step t]

theorem recruit (L c B H extra : ℚ)
    (bad : B ≤ 8*H) (skips : extra ≤ 2*H)
    (h : 18*H < L*(1-c)) :
    L < L*(2-c) - 2*B - extra := by linarith

end ClockMesh
