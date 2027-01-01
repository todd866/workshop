import Mathlib

/-! Finite, separated substitutions in KIT_ROAM.md. Population size m+1. -/
namespace KitRoam
open Finset

section Gates
variable {I V : Type} [DecidableEq I] [AddCommGroup V] [Module (ZMod 2) V]

def wire (b : I → V) (i j k : I) := if k = i then b i + b j else b k

theorem undo (b : I → V) {i j : I} (ne : i ≠ j) :
    wire (wire b i j) i j = b := by
  have dbl : b j + b j = 0 := by
    have z : (1:ZMod 2) + 1 = 0 := by decide
    simpa [add_smul] using congrArg (fun c : ZMod 2 => c • b j) z
  funext k
  by_cases h : k = i
  · subst k; simp [wire, ne.symm, add_assoc, dbl]
  · simp [wire, h]

omit [Module (ZMod 2) V] in
theorem lock (b : I → V) {i j k : I} (nz : b j ≠ 0)
    (same : wire b i j k = b k) : k ≠ i := by
  intro h
  subst k
  simp [wire, nz] at same

omit [Module (ZMod 2) V] [DecidableEq I] in
theorem flip_changes (b : I → V) (j : I) (nz : b j ≠ 0) (x : V) :
    x + b j ≠ x := by simp [nz]

theorem target_coordinates (b : I → V) {i j : I} (ne : i ≠ j)
    (x : I → ZMod 2) [Fintype I] :
    ∑ k, Function.update x j (x j + x i) k • wire b i j k = ∑ k, x k • b k := by
  have dbl : x i + x i = 0 := by generalize x i = a; fin_cases a <;> decide
  have row (k : I) :
      Function.update x j (x j + x i) k • wire b i j k =
        x k • b k + (if k = i then x i • b j else 0) +
          (if k = j then x i • b j else 0) := by
    by_cases h : k = i
    · subst k; simp [wire, ne, smul_add]
    by_cases h' : k = j
    · subst k; simp [wire, ne.symm, add_smul]
    simp [wire, h, h']
  simp_rw [row]
  simp [sum_add_distrib, add_assoc, ← add_smul, dbl]
end Gates

noncomputable section

def fix (m : ℕ) (a b : ℝ) :=
  if a = b then 1 / (m+1:ℝ) else b^m*(b-a)/(b^(m+1)-a^(m+1))

theorem harmonic (a b : ℝ) (k : ℕ) (z : ℝ) (hz : b*z = a) :
    b*((1-z^(k+2))-(1-z^(k+1))) + a*((1-z^k)-(1-z^(k+1))) = 0 := by
  rw [← hz]
  ring

theorem balance (m : ℕ) (a b : ℝ) :
    a^m*fix m a b = b^m*fix m b a := by
  by_cases h : a = b
  · subst a; rfl
  simp only [fix, h, Ne.symm h, ↓reduceIte]
  rw [show a-b = -(b-a) by ring, show a^(m+1)-b^(m+1) = -(b^(m+1)-a^(m+1)) by ring]
  rw [mul_neg, neg_div_neg_eq]
  ring

theorem positive_floor {a b : ℝ} (ha : 0 < a) (hb : a < b) (m : ℕ) :
    (b-a)/b ≤ fix m a b := by
  have bp := ha.trans hb
  have h := pow_lt_pow_left₀ hb ha.le (Nat.succ_ne_zero m)
  simp only [fix, hb.ne, ↓reduceIte]
  rw [div_le_div_iff₀ bp (sub_pos.mpr h)]
  calc
    _ ≤ (b-a)*b^(m+1) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg ha.le _)) (sub_nonneg.mpr hb.le)
    _ = _ := by ring

theorem costly_exit {a b : ℝ} (hb : 0 < b) (ha : b < a) (m : ℕ) :
    fix m a b ≤ (b/a)^m := by
  have h := pow_lt_pow_left₀ ha hb.le (Nat.succ_ne_zero m)
  simp only [fix, Ne.symm ha.ne, ↓reduceIte]
  rw [div_pow, show b-a = -(a-b) by ring,
      show b^(m+1)-a^(m+1) = -(a^(m+1)-b^(m+1)) by ring, mul_neg, neg_div_neg_eq,
      div_le_div_iff₀ (sub_pos.mpr h) (pow_pos (hb.trans ha) _)]
  have low : b^m ≤ a^m := pow_le_pow_left₀ hb.le ha.le m
  calc
    _ = b^m*(a^(m+1)-b*a^m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left low hb.le) _)
      (pow_nonneg hb.le m)

theorem stationary {X : Type} [Fintype X] (w : X → ℝ) (P : X → X → ℝ)
    (rows : ∀ x, ∑ y, P x y = 1)
    (db : ∀ x y, w x * P x y = w y * P y x) (y : X) :
    ∑ x, w x * P x y = w y := by
  simp_rw [fun x => db x y]
  rw [← mul_sum, rows, mul_one]

theorem equal_decoder_mass {X : Type} [Fintype X] (v : X → ℝ)
    (b : Equiv.Perm X) (m : ℕ) :
    ∑ x, v (b x)^m = ∑ x, v x^m := by
  exact Equiv.sum_comp b (fun i => v i^m)

/-- Once the first qualifying proposal occurs, the conditional mean
of the count of distinct marked targets bounds the hit probability. -/
theorem many_targets {u p e r : ℝ} (lo : 64*u ≤ e)
    (hi : e ≤ p*(7+57*r)) (hr : 0 ≤ r) : 64*u/(7+57*r) ≤ p := by
  exact (div_le_iff₀ (by positivity)).mpr (lo.trans hi)

theorem repeat_bound (a : ℕ → ℝ) {p : ℝ} (h : 0 ≤ p)
    (start : a 0 ≤ 1) (step : ∀ n, a (n+1) ≤ p*a n) (k : ℕ) : a k ≤ p^k := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ']
    exact (step k).trans (mul_le_mul_of_nonneg_left ih h)

/-- If the decoder has a successful column with high probability during
the transient, compare that event with uniform wiring at equilibrium. -/
theorem separation {found equilibrium : ℝ}
    (a : 9999/10000 ≤ found) (b : equilibrium ≤ 15/32767) :
    9994/10000 < found-equilibrium := by linarith

end
end KitRoam
