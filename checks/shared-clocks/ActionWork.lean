import ActionBath

namespace ActionWork
open Finset

variable {S : Type} [Fintype S]

structure Channel (S : Type) [Fintype S] where
  p : S → S → ℝ
  pos : ∀ i j, 0 ≤ p i j
  row : ∀ i, ∑ j, p i j = 1
  col : ∀ j, ∑ i, p i j = 1

noncomputable def avg (P : Channel S) (f : S → S → ℝ) : ℝ :=
  ∑ i, ∑ j, P.p i j * f i j

theorem cancel (P : Channel S) (g : S → ℝ) :
    avg P (fun i j => g j - g i) = 0 := by
  unfold avg
  simp only [mul_sub, sum_sub_distrib]
  conv_lhs =>
    lhs
    rw [sum_comm]
  simp_rw [← sum_mul, P.row, P.col, one_mul, sub_self]

-- Q,E are twice the centred charge and energy. D is twice the mean multiplicity.
noncomputable def drop (P : Channel S) (Q E : S → ℝ) (D : ℝ) : ℝ :=
  avg P (fun i j => (D-Q i)*(E i-E j)) / (2*D*Fintype.card S)

theorem ledger (P : Channel S) (Q E : S → ℝ) (D a : ℝ) :
    2*a*avg P (fun i j => (D-Q i)*(E i-E j)) +
      avg P (fun i j => (E j-a*Q i)^2) = ∑ i, (E i-a*Q i)^2 := by
  have h := cancel P (fun i => (E i)^2-2*a*D*E i)
  have g : avg P (fun i _ => (E i-a*Q i)^2) = ∑ i, (E i-a*Q i)^2 := by
    unfold avg
    simp_rw [← sum_mul, P.row, one_mul]
  rw [← g, ← add_zero (avg P (fun i _ => (E i-a*Q i)^2)), ← h]
  unfold avg
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

variable {I : Type} [Fintype I] [DecidableEq I]

def toggle (i : I) : Equiv.Perm (I → Bool) where
  toFun s j := if i = j then !s j else s j
  invFun s j := if i = j then !s j else s j
  left_inv s := by funext j; by_cases h : i = j <;> simp [h]
  right_inv s := by funext j; by_cases h : i = j <;> simp [h]

def sign (s : I → Bool) (i : I) : ℝ := if s i then 1 else -1

theorem ortho (i j : I) :
    ∑ s : I → Bool, sign s i * sign s j =
      if i = j then (Fintype.card (I → Bool) : ℝ) else 0 := by
  by_cases h : i = j
  · subst j
    have g : ∀ s, sign s i * sign s i = 1 := by
      intro s
      unfold sign
      split <;> norm_num
    simp [g]
  simp only [h, ↓reduceIte]
  have g : ∀ s, sign (toggle i s) i * sign (toggle i s) j = -(sign s i * sign s j) := by
    intro s
    cases hi : s i <;> cases hj : s j <;> simp [sign, toggle, h, hi, hj]
  have he := Equiv.sum_comp (toggle i) (fun s => sign s i * sign s j)
  simp only [g, sum_neg_distrib] at he
  linarith

noncomputable def field (q : I → ℝ) (s : I → Bool) : ℝ := ∑ i, q i * sign s i

theorem moment (q : I → ℝ) :
    ∑ s, (field q s)^2 = (Fintype.card (I → Bool) : ℝ) * ∑ i, (q i)^2 := by
  have inner (s : I → Bool) :
      (field q s)^2 = ∑ i, ∑ j, q i*q j*(sign s i*sign s j) := by
    unfold field
    rw [sq, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [inner]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [← mul_sum, ortho]
  simp [mul_ite, sq, mul_comm]

theorem balance (P : Channel (I → Bool)) (q e : I → ℝ) (D a : ℝ) (hd : 0 < D) :
    4*a*D*drop P (field q) (field e) D +
      avg P (fun i j => (field e j-a*field q i)^2) / Fintype.card (I → Bool)
      = ∑ i, (e i-a*q i)^2 := by
  have ht : ∀ s, field e s-a*field q s = field (fun i => e i-a*q i) s := by
    intro s
    simp [field, mul_sum, sub_mul, sum_sub_distrib, mul_assoc]
  have h := ledger P (field q) (field e) D a
  simp_rw [ht, moment] at h
  have hn : (0:ℝ) < Fintype.card (I → Bool) := by positivity
  unfold drop
  field_simp
  linarith

theorem ceiling (P : Channel (I → Bool)) (q e : I → ℝ) (D a : ℝ)
    (hd : 0 < D) (ha : 0 < a) :
    drop P (field q) (field e) D ≤ (∑ i, (e i-a*q i)^2)/(4*a*D) := by
  have h := balance P q e D a hd
  have hp : 0 ≤ avg P (fun i j => (field e j-a*field q i)^2) := by
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (P.pos i j) (sq_nonneg _)
  apply (le_div_iff₀ (by positivity)).mpr
  linarith [div_nonneg hp (Nat.cast_nonneg (α := ℝ) (Fintype.card (I → Bool)))]

theorem bounded (P : Channel (I → Bool)) (q e : I → ℝ) (D a C : ℝ)
    (hd : 0 < D) (ha : 0 < a) (hc : 0 ≤ C) (hr : ∑ i, q i ≤ D)
    (he : ∀ i, (e i-a*q i)^2 ≤ C*q i) :
    drop P (field q) (field e) D ≤ C/(4*a) := by
  apply (ceiling P q e D a hd ha).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have ht : ∑ i, (e i-a*q i)^2 ≤ C*D := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hr hc)
    rw [mul_sum]
    exact sum_le_sum (fun i _ => he i)
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ 4*a by positivity)]

theorem rounded (P : Channel (I → Bool)) (q e : I → ℝ) (Q : (I → Bool) → ℝ)
    (D a : ℝ) (hd : 0 < D) (ha : 0 < a)
    (herr : ∀ s, |Q s - field q s| ≤ 2) :
    drop P Q (field e) D ≤ (2*(∑ i, (e i-a*q i)^2)+8*a^2)/(4*a*D) := by
  have h := ledger P Q (field e) D a
  have ht : ∀ s, field e s-a*field q s = field (fun i => e i-a*q i) s := by
    intro s
    simp [field, mul_sum, sub_mul, sum_sub_distrib, mul_assoc]
  have hb : ∑ s, (field e s-a*Q s)^2 ≤
      ∑ s, (2*(field (fun i => e i-a*q i) s)^2+8*a^2) := by
    apply sum_le_sum
    intro s _
    rw [← ht]
    have hh := abs_le.mp (herr s)
    have hs : (Q s-field q s)^2 ≤ 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (sub_nonneg.mpr hh.1)]
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg a),
      sq_nonneg (field e s-a*field q s+a*(Q s-field q s))]
  rw [sum_add_distrib, ← mul_sum, moment, sum_const, nsmul_eq_mul, card_univ] at hb
  have hp : 0 ≤ avg P (fun i j => (field e j-a*Q i)^2) := by
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (P.pos i j) (sq_nonneg _)
  have hn : (0:ℝ) < Fintype.card (I → Bool) := by positivity
  unfold drop
  field_simp
  linarith

theorem completion (R : ℕ) (z μ S : ℝ) (hr : ⌈z⌉₊ ≤ R) :
    2*(ActionBath.ways R z : ℝ) =
      (2*R+2-S-2*μ) - ((2*z-S)+2*((⌈z⌉₊:ℝ)-z-μ)) := by
  unfold ActionBath.ways
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem offset (z μ : ℝ) (hz : 0 ≤ z) (hm : 0 ≤ μ) (hu : μ ≤ 1) :
    |((2*((⌈z⌉₊:ℝ)-z-μ)))| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith [Nat.le_ceil z, Nat.ceil_lt_add_one hz]

theorem partition (n m : ℝ) (hn : 0 < n) (hm : 0 < m) :
    n/(2*(3*n+2)) + m/(2*(3*m+2)) - (n+m)/(2*(3*(n+m)+2)) =
      3*n*m*(3*n+3*m+4)/(2*(3*n+2)*(3*m+2)*(3*(n+m)+2)) := by
  field_simp
  ring

theorem splitCost (n m c : ℝ) (hn : 0 < n) (hm : 0 < m) :
    (n+m)/(2*(3*(n+m)+2))-c < n/(2*(3*n+2))-c + (m/(2*(3*m+2))-c) ↔
    c < 3*n*m*(3*n+3*m+4)/(2*(3*n+2)*(3*m+2)*(3*(n+m)+2)) := by
  rw [← partition n m hn hm]
  constructor <;> intro h <;> linarith

open scoped Matrix ComplexConjugate
noncomputable def quantum (U : Matrix S S ℂ) [DecidableEq S]
    (h : U * Uᴴ = 1) (g : Uᴴ * U = 1) : Channel S where
  p i j := Complex.normSq (U j i)
  pos i j := Complex.normSq_nonneg _
  row i := by
    have t := congrArg (fun A : Matrix S S ℂ => (A i i).re) g
    simp [Matrix.mul_apply, Complex.re_sum, Complex.normSq_apply, Complex.mul_re] at t ⊢
    exact t
  col j := by
    have t := congrArg (fun A : Matrix S S ℂ => (A j j).re) h
    simp [Matrix.mul_apply, Complex.re_sum, Complex.normSq_apply, Complex.mul_re] at t ⊢
    exact t

noncomputable def net (n c : ℝ) := 1/(6*n+4)-c/n
noncomputable def threshold (n m : ℝ) := 6*n*m/((6*n+4)*(6*m+4))

theorem larger (n m c : ℝ) (hn : 0 < n) (hm : n < m) :
    net n c < net m c ↔ threshold n m < c := by
  have hp := hn.trans hm
  have h : net m c - net n c = (m-n)/(m*n)*(c-threshold n m) := by
    unfold net threshold
    field_simp
    ring
  rw [← sub_pos, h, mul_pos_iff_of_pos_left (div_pos (sub_pos.mpr hm) (by positivity)), sub_pos]

theorem increasing (n m b : ℝ) (hn : 0 < n) (hm : n < m) (hb : 0 < b) :
    threshold b n < threshold b m := by
  have hp := hn.trans hm
  unfold threshold
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show 0 < b*(6*b+4)*(m-n) by exact mul_pos (by positivity) (sub_pos.mpr hm)]

theorem twoBest (n : ℕ) (hn : 0 < n) (h : n ≠ 2) : net n (1/10) < net 2 (1/10) := by
  rcases lt_or_gt_of_ne h with l|g
  · have : n = 1 := by omega
    subst n
    norm_num [net]
  · have ht : (3:ℝ) ≤ n := by exact_mod_cast g
    have hu : (1:ℝ)/10 < threshold 2 n := by
      unfold threshold
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    by_contra! bad
    have eq : net n (1/10) - net 2 (1/10) =
        ((n:ℝ)-2)/(n*2)*(1/10-threshold 2 n) := by
      unfold net threshold
      field_simp
      ring
    have hx := mul_neg_of_pos_of_neg (div_pos (show (0:ℝ) < n-2 by linarith)
      (show (0:ℝ) < n*2 by positivity)) (sub_neg.mpr hu)
    linarith
end ActionWork
