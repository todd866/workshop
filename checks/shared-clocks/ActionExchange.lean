import Mathlib

namespace ActionExchange

-- x and y are ratios of redshifted rates and gaps. A strict reversal
-- in the two orderings makes one of the two swaps profitable.
def OrderedAt (x y : ℝ) (k : ℕ) : Prop :=
  ∀ m : ℕ, ((k:ℝ)*x < m → (k:ℝ)*y ≤ m) ∧ ((m:ℝ) < k*x → (m:ℝ) ≤ k*y)

theorem swap (p q A B : ℝ) (h : q < p) :
    0 < (p*A+q*B)-(p*B+q*A) ↔ B < A := by
  rw [show (p*A+q*B)-(p*B+q*A) = (p-q)*(A-B) by ring,
    mul_pos_iff_of_pos_left (sub_pos.mpr h), sub_pos]

theorem bracket (x y : ℝ) (k : ℕ) (hx : 0 < x) (hk : 0 < k)
    (h : OrderedAt x y k) : |y-x| ≤ 1/(k:ℝ) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hu := (h (⌊(k:ℝ)*x⌋₊+1)).1 (by push_cast; exact Nat.lt_floor_add_one _)
  have hf := Nat.floor_le (show 0 ≤ (k:ℝ)*x by positivity)
  push_cast at hu
  rw [abs_le, ← neg_div, div_le_iff₀ hp, le_div_iff₀ hp]
  constructor
  · let m := ⌈(k:ℝ)*x⌉₊
    have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
    have hc : (k:ℝ)*x ≤ m := Nat.le_ceil _
    have ht : (m:ℝ) < (k:ℝ)*x+1 := Nat.ceil_lt_add_one (by positivity)
    have hl := (h (m-1)).2 (by rw [Nat.cast_sub hm, Nat.cast_one]; linarith)
    rw [Nat.cast_sub hm, Nat.cast_one] at hl
    linarith
  · linarith

theorem allBundles (x y : ℝ) (hx : 0 < x) :
    (∀ k : ℕ, 0 < k → OrderedAt x y k) ↔ y = x := by
  constructor
  · intro h
    by_contra hn
    have hd := abs_pos.mpr (sub_ne_zero.mpr hn)
    obtain ⟨k,hk⟩ := exists_nat_gt (1/|y-x|)
    have hp : 0 < (k:ℝ) := lt_trans (by positivity) hk
    have hb := bracket x y k hx (by exact_mod_cast hp) (h k (by exact_mod_cast hp))
    linarith [(div_lt_iff₀ hd).mp hk, (le_div_iff₀ hp).mp hb]
  · rintro rfl k _ m
    exact ⟨fun a => a.le, fun a => a.le⟩

theorem staticClocks (N M u v E F : ℝ) (hn : 0 < N) (hm : 0 < M)
    (hu : 0 < u) (hv : 0 < v) (hf : 0 < F) :
    (∀ k : ℕ, 0 < k → OrderedAt (N*u/(M*v)) (N*E/(M*F)) k) ↔ E/u = F/v := by
  rw [allBundles _ _ (by positivity), div_eq_div_iff (by positivity) (by positivity),
    div_eq_div_iff hu.ne' hv.ne']
  constructor
  · intro h
    apply mul_left_cancel₀ (show N*M ≠ 0 by positivity)
    linear_combination h
  · intro h
    linear_combination N*M*h

theorem sharpFinite (k : ℕ) (hk : k ≤ 100) : OrderedAt 1 (101/100) k := by
  intro m
  have h : (k:ℝ) ≤ 100 := by exact_mod_cast hk
  constructor
  · intro h'
    rw [mul_one] at h'
    have ht : k < m := by exact_mod_cast h'
    have ht' : (k:ℝ)+1 ≤ m := by exact_mod_cast ht
    linarith
  · intro h'
    linarith [Nat.cast_nonneg (α := ℝ) k]

theorem firstFailure : ¬ OrderedAt 1 (101/100) 101 := by
  intro h
  have := (h 102).1 (by norm_num)
  norm_num at this

-- A common decreasing population profile for the two aggregate phase rates.
-- x,y are dimensionless and the second clock sets each comparison unit.
noncomputable def released (f : ℝ → ℝ) (x y : ℝ) (k m : ℕ) : ℝ :=
  (f (k*x) - f m) * (k*y - m)

theorem noSwap (f : ℝ → ℝ) (hf : StrictAnti f) (x y : ℝ) (k : ℕ) :
    (∀ m : ℕ, released f x y k m ≤ 0) ↔ OrderedAt x y k := by
  unfold OrderedAt released
  apply forall_congr'
  intro m
  constructor
  · intro h
    constructor
    · intro h'
      by_contra! bad
      exact (not_lt.mpr h) (mul_pos (sub_pos.mpr (hf h')) (sub_pos.mpr bad))
    · intro h'
      by_contra! bad
      exact (not_lt.mpr h) (mul_pos_of_neg_of_neg (sub_neg.mpr (hf h')) (sub_neg.mpr bad))
  · intro h
    rcases lt_trichotomy ((k:ℝ)*x) m with lt|eq|gt
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hf lt).le) (sub_nonpos.mpr (h.1 lt))
    · rw [eq, sub_self, zero_mul]
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf gt).le) (sub_nonneg.mpr (h.2 gt))

theorem commonAction (f : ℝ → ℝ) (h : StrictAnti f) (N M u v E F : ℝ)
    (hn : 0 < N) (hm : 0 < M) (hu : 0 < u) (hv : 0 < v) (hf : 0 < F) :
    (∀ k : ℕ, 0 < k → ∀ m : ℕ, released f (N*u/(M*v)) (N*E/(M*F)) k m ≤ 0)
    ↔ E/u = F/v := by
  simp_rw [noSwap f h]
  exact staticClocks N M u v E F hn hm hu hv hf

theorem witness (f : ℝ → ℝ) (hf : StrictAnti f) :
    released f 1 (101/100) 101 102 = (f 101 - f 102)/100 ∧
    0 < released f 1 (101/100) 101 102 := by
  have h : released f 1 (101/100) 101 102 = (f 101 - f 102)/100 := by
    unfold released
    norm_num
    ring
  rw [h]
  exact ⟨rfl, div_pos (sub_pos.mpr (hf (by norm_num))) (by norm_num)⟩

-- If the preparation orders populations by energy, the frequency drops out.
theorem energyOnly (f : ℝ → ℝ) (hf : StrictAnti f) (y : ℝ) (k m : ℕ) :
    released f y y k m ≤ 0 :=
  (noSwap f hf y y k).mpr (fun _ => ⟨fun a => a.le, fun a => a.le⟩) m

-- Uniform rescaling of all gaps leaves the comparison unchanged.
theorem scale (N M E F c : ℝ) (hc : c ≠ 0) :
    N*(c*E)/(M*(c*F)) = N*E/(M*F) := by
  rw [mul_left_comm N c, mul_left_comm M c, mul_div_mul_left _ _ hc]

-- Independent binary sites. Divide both string probabilities by the
-- probability that every site is in its ground state.
theorem odds (a b : ℝ) (k m : ℕ) :
    (Real.exp (-a))^k * (Real.exp (-b))^m =
      Real.exp (-(k*a + m*b)) := by
  rw [neg_add, Real.exp_add, ← mul_neg, ← mul_neg,
    Real.exp_nat_mul, Real.exp_nat_mul]

theorem exponential (t : ℝ) (ht : 0 < t) :
    StrictAnti (fun x : ℝ => Real.exp (-(t*x))) := by
  intro a b h
  exact Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left h ht))

theorem finiteAction (x y : ℝ) (k : ℕ) (hx : 0 < x) (hk : 0 < k)
    (f : ℝ → ℝ) (hf : StrictAnti f) (h : ∀ m : ℕ, released f x y k m ≤ 0) :
    |y/x-1| ≤ 1/((k:ℝ)*x) := by
  rw [div_sub_one hx.ne', abs_div, abs_of_pos hx, ← div_div]
  exact div_le_div_of_nonneg_right (bracket x y k hx hk ((noSwap f hf x y k).mp h)) hx.le
end ActionExchange
