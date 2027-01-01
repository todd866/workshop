import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Resident funding of a shared clock, KIT_RESERVE.md.
    Units are 1/32 of one input packet. -/

namespace KitReserve

-- The two optional gate charges are paid on every use, not just copies.
theorem one_low (m : ℕ) (lo : 12 ≤ m) (hi : m ≤ 14) :
    m ≤ 6+8 ∧ 6+8-m ≤ 2 ∧ 6+8-m+8 < m := by omega

theorem refuel (m b : ℕ) (hm : m ≤ 14) :
    m + 6 + (6+6) ≤ b+32 := by omega

-- Strictly more work left for a cheaper gate in an otherwise identical encounter.
theorem saving (m b : ℕ) (hm : m ≤ 13) :
    (b+32-(m+1)-6) + 1 = b+32-m-6 := by omega

-- A solvent edge has a full reserve if the endpoints currently differ.
-- d is the right phase minus the left in {-1,0,1}.
def Safe (d : ℤ) (b : ℕ) : Prop :=
  -1 ≤ d ∧ d ≤ 1 ∧ b ≤ 6 ∧ (d ≠ 0 → b = 6)

def intake (d : ℤ) : ℕ := if d = 0 then 32 else 8

theorem paid_move (d e : ℤ) (b : ℕ) (h : Safe d b)
    (step : (0 ≤ d ∧ e = d - 1) ∨ (d ≤ 0 ∧ e = d + 1)) :
    14 ≤ b + intake d ∧
    Safe e (min 6 (b + intake d - 14)) ∧
    (d = 0 → 14 + 6 + 12 ≤ b + intake d) := by
  unfold Safe at *
  unfold intake
  split_ifs <;> omega

-- A forced series of unrestricted moves. A zero residue is a high packet.
def holds : ℕ → ℕ → ℕ → ℕ → Bool
  | _, _, _, 0 => true
  | m, d, b, k+1 =>
    let v := b + if d = 0 then 32 else 8
    decide (m ≤ v) && holds m ((d+1)%3) (min 6 (v-m)) k

theorem four_uses :
    ∀ m : Fin 15, 12 ≤ m.val → ∀ d : Fin 3, ∀ b : Fin 7,
      holds m.val d.val b.val 4 = false := by decide

theorem three_insufficient :
    holds 12 2 6 3 = true ∧ holds 12 2 6 4 = false := by decide

-- One flipped output at most, so a nonwaiting donor cannot found a YY edge directly.
def offspring (d x y : Bool) := (d ^^ x, d ^^ y)

theorem single_error (x y : Bool) (h : ¬(x = true ∧ y = true)) :
    offspring false x y ≠ (true,true) := by
  cases x <;> cases y <;> simp_all [offspring]

theorem faithful (d : Bool) : offspring d false false = (d,d) := by
  cases d <;> rfl

-- Conservation on a full device, including the charge of a daughter.
theorem full_balance (b o : ℕ) (hb : b ≤ 6) (ho : o = 0 ∨ o = 12) :
    32+b = 14+6+o+(32+b-14-6-o) := by omega

-- Given a uniform chance p of leaving a nonfinal stage in each block,
-- the tail of its residence probability has a geometric bound.
theorem tail (u : ℕ → ℝ) {p : ℝ} (hp : p ≤ 1) (start : u 0 ≤ 1)
    (step : ∀ k, u (k+1) ≤ (1-p)*u k) (k : ℕ) :
    u k ≤ (1-p)^k := by
  induction k with
  | zero => simpa using start
  | succ k ih =>
    rw [pow_succ']
    exact (step k).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp))

theorem eventual (u : ℕ → ℝ) {p : ℝ} (pos : 0 < p) (hp : p ≤ 1)
    (start : u 0 ≤ 1) (low : ∀ k, 0 ≤ u k)
    (step : ∀ k, u (k+1) ≤ (1-p)*u k) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp)
      (sub_lt_self _ pos)) low (tail u hp start step)

end KitReserve
