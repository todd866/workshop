import Mathlib

namespace KitPhaseCut
open Finset

def toll (a b : ℕ) (bad : Bool) : ℕ := if bad ∧ a = b ∧ 0 < a then 1 else 0

def price (a b : ℕ) (bad : Bool) := max a b + toll a b bad

theorem accounting (a b : ℕ) (bad : Bool) :
    2 * price a b bad = a + b + Nat.dist a b + 2 * toll a b bad := by
  unfold price Nat.dist
  omega

-- Each edge spends at least one contact per level of its busier end.
-- A first unilateral move leaves the other end one contact behind.
theorem lower (a b n : ℕ) (bad : Bool) (ha : a ≤ n) (hb : b ≤ n)
    (first : bad → 0 < a → a < n ∨ b < n) : price a b bad ≤ n := by
  unfold price toll
  split
  · rename_i h
    have := first h.1 h.2.2
    omega
  · omega

theorem counts (a b : ℕ) (h : b ≤ a) (bad : Bool) :
    (if bad then a + (if a = b ∧ 0 < a then 1 else 0) else a) =
      price a b bad := by
  cases bad <;> simp [price,toll,max_eq_left h]

theorem stagger (s t k : ℕ) (bad : (s+1)%2 = t%2) :
    (s+(k+1))%2 = (t+k)%2 := by omega

theorem network {E : Type} (edges : Finset E) (a b : E → ℕ) (bad : E → Bool) :
    2 * ∑ i ∈ edges, price (a i) (b i) (bad i) =
    (∑ i ∈ edges, (a i + b i)) + (∑ i ∈ edges, Nat.dist (a i) (b i)) +
      2 * ∑ i ∈ edges, toll (a i) (b i) (bad i) := by
  simp only [mul_sum, ← sum_add_distrib, accounting]

def crossing (a b k : ℕ) := if min a b ≤ k ∧ k < max a b then 1 else (0 : ℕ)

theorem levels (a b d : ℕ) (ha : a ≤ d) (hb : b ≤ d) :
    ∑ k ∈ range d, crossing a b k = Nat.dist a b := by
  unfold crossing
  rw [← sum_filter]
  have he : (range d).filter (fun k => min a b ≤ k ∧ k < max a b) =
      Ico (min a b) (max a b) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [he]
  simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Ico, Nat.dist]
  omega

theorem cut_bound {E : Type} (edges : Finset E) (a b : E → ℕ) (d c : ℕ)
    (ha : ∀ i ∈ edges, a i ≤ d) (hb : ∀ i ∈ edges, b i ≤ d)
    (hc : ∀ k ∈ range d, c ≤ ∑ i ∈ edges, crossing (a i) (b i) k) :
    d*c ≤ ∑ i ∈ edges, Nat.dist (a i) (b i) := by
  calc
    d*c = ∑ _k ∈ range d, c := by simp
    _ ≤ ∑ k ∈ range d, ∑ i ∈ edges, crossing (a i) (b i) k := sum_le_sum hc
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i hi => levels _ _ _ (ha i hi) (hb i hi)

end KitPhaseCut

namespace KitPhaseCut

def defect (a b : ℕ) (bad : Bool) := Nat.dist a b + 2 * toll a b bad

def miss (a b : ℕ) (bad : Bool) : ℕ :=
  if bad then (if a%2 = b%2 then 1 else 0) else (if a%2 = b%2 then 0 else 1)

theorem frustration (a b : ℕ) (bad : Bool) (ha : 0 < a) :
    bad.toNat + miss a b bad ≤ defect a b bad := by
  cases bad <;> simp [defect, miss, toll, Nat.dist] <;> split_ifs <;> omega

theorem two_levels (a b m : ℕ) (bad : Bool) (hm : 0 < m)
    (ha : m ≤ a ∧ a ≤ m+1) (hb : m ≤ b ∧ b ≤ m+1) :
    defect a b bad = bad.toNat + miss a b bad := by
  cases bad <;> simp [defect, miss, toll, Nat.dist] <;> split_ifs <;> omega

theorem final_alignment (a b s t : ℕ) (ha : 0 < a)
    (best : defect a b (decide (s%2 ≠ t%2)) = (decide (s%2 ≠ t%2)).toNat) :
    (s+a)%2 = (t+b)%2 ∧ Nat.dist a b ≤ 1 := by
  by_cases h : s%2 = t%2
  · simp [h, defect, toll, Nat.dist] at best
    unfold Nat.dist
    omega
  · simp [h, defect, toll, Nat.dist] at best
    unfold Nat.dist
    split_ifs at best <;> omega

end KitPhaseCut

namespace KitPhaseCut

-- Heights are signed because two initially high spins start at -1.
theorem available (x y : ℤ) (h : x ≤ y) (gap : y ≤ x+1) :
    x+1 ≤ y+1 ∧ y ≤ (x+1)+1 := by omega

theorem seed (s t : ℤ) :
    max (s-t) 0 - s = max (t-s) 0 - t ∧
    (s+max (s-t) 0)%2 = (t+max (t-s) 0)%2 := by omega

theorem change (s t a b : ℤ) (h : a-s = b-t) :
    (a+s)%2 = (b+t)%2 ∧ (a+1)-s = (b+1)-t := by omega

end KitPhaseCut
