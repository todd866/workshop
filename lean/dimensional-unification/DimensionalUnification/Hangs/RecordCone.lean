import DimensionalUnification.Core.Horizon
import DimensionalUnification.Hangs.IsotropyFromSync

/-!
# The record's directions carry the horizon's light cone, and its area

`S6b` has a record with a count and `m` phase directions. A horizon is in a spacetime of dimension `d` with Minkowski's cone. Here the
cone, the dimension and the area come from the record.

A displacement in the record is a count together with a phase along each direction, all in ticks: a vector on `Fin (m + 1)`
with the count first. An interval on displacements is a symmetric matrix `g`. Two things are asked of it (`RecordInterval`):

* `blind`: it does not distinguish a phase from its reverse. The record cannot either: reversing one direction leaves the relation "registers"
  unchanged (`registers_reverse`, proved).
* `light`: a full turn is light-like. Along each direction the count `T` passes while the phase runs through its extent `L X`.

**The cone.**
* `interval_eq`: such an interval is `-t² + ∑ (T / L X)² x²` up to a factor. There is one time direction and `m` space
  directions, whatever the extents are.
* `minkowski_iff`: in ticks it is Minkowski's exactly when `T = L X` in every direction. By `S6b.count_eq_extent` that is
  synchronisation.

**The area.** A patch is `a` steps along one direction by `b` along another.
* `patch_card`, `patch_written`: a synchronised record with shared separations holds exactly `a b` registrations on it.
* `area_eq`: its area, by the record's own interval, is `(T / L X)(T / L Y) a b`.
* `area_counts_iff`: with three or more directions, area is the number of registrations on every patch exactly when the record is
  synchronised, so exactly when the interval is Minkowski's. With two directions it is not enough (`two_directions_fail`).

**Quadratic is the same as smooth** (`of_scaling`): an interval that goes by the square of its scale is quadratic exactly when it is
smooth at no displacement, and that is what is taken. A Finsler length goes by the scale too, and is not smooth there. **`blind` need not
be taken of every length** (`of_cone`): it is enough that the light cone is unchanged when a phase is reversed, as the relation
"registers" is. `Together.ReadBy.ofCone` uses it.

**What this leaves assumed.** That there is an interval, smooth in the displacement, that goes by the square of its scale; that its light
cone is blind, as the record is; `light`; and the inputs of `S6b`. The area here is of a flat patch. A full record cannot register more
without more patch: that a crossing adds patch for exactly what it registers (`Chain.Registers.area_counts`) stays assumed.
-/

namespace DimensionalUnification.RecordCone

open DimensionalUnification.S6
open Matrix Finset

noncomputable section

/-! ## 1. The record cannot tell a phase from its reverse -/

section Reverse

variable {m : ℕ} {L : Fin m → ℕ} [∀ X, NeZero (L X)]

/-- Reverse the phase along `X`. -/
def reverse (X : Fin m) (c : S6b.Phase L) : S6b.Phase L := Function.update c X (-c X)

omit [∀ X, NeZero (L X)] in
theorem reverse_reverse (X : Fin m) (c : S6b.Phase L) : reverse X (reverse X c) = c := by
  simp [reverse]

omit [∀ X, NeZero (L X)] in
/-- **The relation "registers" is unchanged when a phase is reversed**, in a record with every combination written and every
extent equal to the count. -/
theorem registers_reverse {T : ℕ} (hT : ∀ X, L X = T) (X : Fin m) (r c : S6b.Phase L) :
    S6b.Registers Set.univ T (reverse X r) (reverse X c) ↔ S6b.Registers Set.univ T r c := by
  have key : ∀ r c : S6b.Phase L, S6b.Registers Set.univ T r c →
      S6b.Registers Set.univ T (reverse X r) (reverse X c) := by
    rintro r c ⟨-, Y, k, hk, rfl⟩
    refine ⟨Set.mem_univ _, Y, ?_⟩
    by_cases hY : Y = X
    · subst hY
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact ⟨0, hk, by simp⟩
      · refine ⟨T - k, by omega, ?_⟩
        funext Z
        by_cases hZ : Z = Y
        · subst hZ
          have h0 : ((T : ℕ) : ZMod (L Z)) = 0 := by rw [← hT Z]; exact ZMod.natCast_self _
          simp [reverse, S6b.axis, Nat.cast_sub hk.le, h0]
          ring
        · simp [reverse, S6b.axis, hZ]
    · refine ⟨k, hk, ?_⟩
      funext Z
      by_cases hZ : Z = X
      · subst hZ
        simp [reverse, S6b.axis, Ne.symm hY]
      · simp [reverse, hZ]
  refine ⟨fun h => ?_, key r c⟩
  simpa only [reverse_reverse] using key _ _ h

end Reverse

/-! ## 2. The interval -/

variable {m : ℕ}

/-- The interval of a displacement. -/
def quad {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ := v ⬝ᵥ (g *ᵥ v)

/-- One full turn along `X`: the count `T` passes while the phase runs through its extent. -/
def turn (T : ℝ) (L : Fin m → ℝ) (X : Fin m) : Fin (m + 1) → ℝ := Pi.single 0 T + Pi.single X.succ (L X)

/-- An interval on the record's displacements that sees no more than the record does. -/
structure RecordInterval (T : ℝ) (L : Fin m → ℝ) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Prop where
  symm : g.IsSymm
  /-- It does not tell a phase from its reverse. -/
  blind : ∀ (X : Fin m) v, quad g (Function.update v X.succ (-v X.succ)) = quad g v
  /-- A full turn is light-like. -/
  light : ∀ X, quad g (turn T L X) = 0

theorem quad_pair {d : ℕ} {g : Matrix (Fin d) (Fin d) ℝ} (hg : g.IsSymm) {i j : Fin d} (a b : ℝ) :
    quad g (Pi.single i a + Pi.single j b) = a ^ 2 * g i i + 2 * a * b * g i j + b ^ 2 * g j j := by
  have hs : g j i = g i j := hg.apply i j
  simp only [quad, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single, Pi.smul_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, col_apply, hs]
  ring

/-- **THEOREM** (an interval that goes by the square of the scale is quadratic). Nothing else is asked of it but that it is smooth. -/
theorem quad_of_scaling {d : ℕ} {f : (Fin d → ℝ) → ℝ} (smooth : ContDiff ℝ 2 f) (scale : ∀ (t : ℝ) v, f (t • v) = t ^ 2 * f v) :
    ∃ g : Matrix (Fin d) (Fin d) ℝ, g.IsSymm ∧ ∀ v, f v = quad g v := by
  have d1 : Differentiable ℝ f := smooth.differentiable (by norm_num)
  have d2 : Differentiable ℝ (fderiv ℝ f) := (smooth.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  let B := fderiv ℝ (fderiv ℝ f) 0
  have key : ∀ v, B v v = 2 * f v := fun v => by
    have line : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t • v) v t := fun t => by simpa using (hasDerivAt_id t).smul_const v
    have a : ∀ t : ℝ, fderiv ℝ f (t • v) v = 2 * t * f v := fun t => by
      have h1 := (d1 (t • v)).hasFDerivAt.comp_hasDerivAt t (line t)
      have h2 : HasDerivAt (fun t : ℝ => f (t • v)) (2 * t * f v) t := by
        simp only [scale]
        simpa using (hasDerivAt_pow 2 t).mul_const (f v)
      exact h1.unique h2
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ f (t • v) v) (B v v) 0 := by
      have h := (d2 ((0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (line 0)
      rw [zero_smul] at h
      exact (h.clm_apply (hasDerivAt_const (0 : ℝ) v)).congr_deriv (by simp [B])
    have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (t • v) v) (2 * f v) 0 := by
      simp only [a]
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (f v)
    exact h1.unique h2
  let c : Fin d → Fin d → ℝ := fun i j => B (Pi.single i 1) (Pi.single j 1)
  have ex : ∀ v : Fin d → ℝ, v = ∑ i, v i • (Pi.single i 1 : Fin d → ℝ) := fun v => by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have e : ∀ v, B v v = ∑ i, ∑ j, v i * (c i j * v j) := fun v => by
    calc B v v = B (∑ i, v i • (Pi.single i 1 : Fin d → ℝ)) (∑ j, v j • (Pi.single j 1 : Fin d → ℝ)) := by rw [← ex v]
      _ = _ := by
        rw [map_sum B, _root_.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, _root_.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm (v j)]
  have e' : ∀ v, B v v = ∑ i, ∑ j, v i * (c j i * v j) := fun v => by
    rw [e, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨Matrix.of fun i j => (c i j + c j i) / 4, by ext i j; rw [transpose_apply, of_apply, of_apply, add_comm], fun v => ?_⟩
  have q : 4 * quad (Matrix.of fun i j => (c i j + c j i) / 4) v = B v v + B v v := by
    show 4 * (v ⬝ᵥ (Matrix.of (fun i j => (c i j + c j i) / 4) *ᵥ v)) = _
    conv_rhs => enter [1]; rw [e]
    rw [e', ← Finset.sum_add_distrib, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [of_apply]; ring
  rw [key] at q
  linarith

variable {T : ℝ} {L : Fin m → ℝ} {g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}

namespace RecordInterval

/-- **THEOREM** (what quadratic asks is that it is smooth). A smooth interval that goes by the square of the scale, does not distinguish a phase from
its reverse, and has a full turn light-like, is one of these. -/
theorem of_scaling {f : (Fin (m + 1) → ℝ) → ℝ} (smooth : ContDiff ℝ 2 f) (scale : ∀ (t : ℝ) v, f (t • v) = t ^ 2 * f v)
    (blind : ∀ (X : Fin m) v, f (Function.update v X.succ (-v X.succ)) = f v) (light : ∀ X, f (turn T L X) = 0) :
    ∃ g, RecordInterval T L g ∧ ∀ v, f v = quad g v := by
  obtain ⟨g, hg, h⟩ := quad_of_scaling smooth scale
  exact ⟨g, ⟨hg, fun X v => by rw [← h, ← h, blind], fun X => by rw [← h, light]⟩, h⟩

theorem _root_.DimensionalUnification.RecordCone.off_diag_of_blind (symm : g.IsSymm)
    (blind : ∀ (X : Fin m) v, quad g (Function.update v X.succ (-v X.succ)) = quad g v) {i : Fin (m + 1)} {X : Fin m}
    (hi : i ≠ X.succ) : g i X.succ = 0 := by
  have h1 := blind X (Pi.single i 1 + Pi.single X.succ 1)
  have e : Function.update (Pi.single i 1 + Pi.single X.succ 1 : Fin (m + 1) → ℝ) X.succ
      (-(Pi.single i 1 + Pi.single X.succ 1 : Fin (m + 1) → ℝ) X.succ) = Pi.single i 1 + Pi.single X.succ (-1) := by
    funext j
    by_cases hj : j = X.succ
    · subst hj; simp [Ne.symm hi]
    · simp [hj]
  rw [e, quad_pair symm, quad_pair symm] at h1
  linarith

theorem off_diag (h : RecordInterval T L g) {i : Fin (m + 1)} {X : Fin m} (hi : i ≠ X.succ) : g i X.succ = 0 :=
  off_diag_of_blind h.symm h.blind hi

/-- **The interval is forced up to a factor**: one time direction, and in every other direction the same sign. -/
theorem interval_eq (h : RecordInterval T L g) (hL : ∀ X, L X ≠ 0) :
    g = (-g 0 0) • diagonal (Fin.cons (-1) fun X => (T / L X) ^ 2) := by
  ext i j
  rw [Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    refine Fin.cases ?_ (fun X => ?_) i
    · simp
    · have h1 := h.light X
      rw [turn, quad_pair h.symm, h.off_diag (Fin.succ_ne_zero X).symm] at h1
      have := hL X
      rw [Fin.cons_succ]
      field_simp
      linarith
  · rw [ite_eq_right hij, mul_zero]
    revert hij
    refine Fin.cases (fun hij => ?_) (fun X hij => h.off_diag hij) j
    revert hij
    refine Fin.cases (fun hij => absurd rfl hij) (fun X hij => ?_) i
    rw [← h.symm.apply, h.off_diag (Ne.symm hij)]

end RecordInterval

theorem quad_triple {d : ℕ} {g : Matrix (Fin d) (Fin d) ℝ} (hg : g.IsSymm) {i j k : Fin d} (a b c : ℝ) :
    quad g (Pi.single i a + Pi.single j b + Pi.single k c) =
      a ^ 2 * g i i + b ^ 2 * g j j + c ^ 2 * g k k + 2 * a * b * g i j + 2 * a * c * g i k + 2 * b * c * g j k := by
  have h1 : g j i = g i j := hg.apply i j
  have h2 : g k i = g i k := hg.apply i k
  have h3 : g k j = g j k := hg.apply j k
  simp only [quad, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single, Pi.smul_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, col_apply, h1, h2, h3]
  ring

/-- **THEOREM** (it is enough that the light cone is blind). What the record tells is which displacements are light-like, and that is unchanged when
a phase is reversed (`registers_reverse`). Then no length distinguishes a phase from its reverse. -/
theorem RecordInterval.of_cone (hg : g.IsSymm) (h0 : g 0 0 ≠ 0) (hT : T ≠ 0) (hL : ∀ X, L X ≠ 0)
    (cone : ∀ (X : Fin m) v, quad g v = 0 → quad g (Function.update v X.succ (-v X.succ)) = 0) (light : ∀ X, quad g (turn T L X) = 0) :
    RecordInterval T L g := by
  have flip : ∀ (X : Fin m) (j : Fin (m + 1)) (t u w : ℝ), j ≠ X.succ →
      Function.update (Pi.single 0 t + Pi.single X.succ u + Pi.single j w : Fin (m + 1) → ℝ) X.succ
        (-(Pi.single 0 t + Pi.single X.succ u + Pi.single j w : Fin (m + 1) → ℝ) X.succ) =
      Pi.single 0 t + Pi.single X.succ (-u) + Pi.single j w := fun X j t u w hj => by
    funext i
    by_cases hi : i = X.succ
    · subst hi; simp [(Fin.succ_ne_zero X), hj.symm]
    · simp [hi]
  have time : ∀ X : Fin m, g 0 X.succ = 0 ∧ T ^ 2 * g 0 0 + L X ^ 2 * g X.succ X.succ = 0 := fun X => by
    have h1 := light X
    have e : turn T L X = Pi.single 0 T + Pi.single X.succ (L X) + Pi.single 0 0 := by rw [turn, Pi.single_zero, add_zero]
    have h2 := cone X _ h1
    rw [e, flip X 0 _ _ _ (Fin.succ_ne_zero X).symm, quad_triple hg] at h2
    rw [turn, quad_pair hg] at h1
    have : T * L X * g 0 X.succ = 0 := by linarith
    exact ⟨(mul_eq_zero.1 this).resolve_left (mul_ne_zero hT (hL X)), by linarith⟩
  have space : ∀ X Y : Fin m, X ≠ Y → g X.succ Y.succ = 0 := fun X Y hXY => by
    have hj : Y.succ ≠ X.succ := fun h => hXY (Fin.succ_injective _ h).symm
    let k := L X * L Y * g X.succ Y.succ / g 0 0
    have hk : k * g 0 0 = L X * L Y * g X.succ Y.succ := div_mul_cancel₀ _ h0
    have key : ∀ σ : ℝ, σ ^ 2 = 1 → 0 ≤ -(σ * k) → g X.succ Y.succ = 0 := fun σ hσ hs => by
      have ht : Real.sqrt (2 * T ^ 2 - 2 * (σ * k)) ^ 2 = 2 * T ^ 2 - 2 * (σ * k) := Real.sq_sqrt (by nlinarith [sq_nonneg T])
      have tX := time X
      have tY := time Y
      have null : quad g (Pi.single 0 (Real.sqrt (2 * T ^ 2 - 2 * (σ * k))) + Pi.single X.succ (L X) + Pi.single Y.succ (σ * L Y)) = 0 := by
        rw [quad_triple hg, tX.1, tY.1, ht, mul_pow, hσ]
        linear_combination tX.2 + tY.2 - 2 * σ * hk
      have h2 := cone X _ null
      rw [flip X Y.succ _ _ _ hj, quad_triple hg, tX.1, tY.1, ht, mul_pow, hσ] at h2
      have z : σ * (L X * L Y * g X.succ Y.succ) = 0 := by linear_combination (-1 / 4) * h2 + (1 / 4) * tX.2 + (1 / 4) * tY.2 - (1 / 2) * σ * hk
      have s0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
      exact (mul_eq_zero.1 ((mul_eq_zero.1 z).resolve_left s0)).resolve_left (mul_ne_zero (hL X) (hL Y))
    rcases le_total 0 k with h | h
    · exact key (-1) (by norm_num) (by linarith)
    · exact key 1 (by norm_num) (by linarith)
  have diag : g = diagonal fun i => g i i := by
    ext i j
    rw [diagonal_apply]
    split_ifs with hij
    · rw [hij]
    · revert hij
      refine Fin.cases (fun hij => ?_) (fun X hij => ?_) i
      · revert hij
        exact Fin.cases (fun h => absurd rfl h) (fun Y _ => (time Y).1) j
      · revert hij
        exact Fin.cases (fun _ => (hg.apply _ _).trans (time X).1) (fun Y h => space X Y fun e => h (by rw [e])) j
  refine ⟨hg, fun X v => ?_, light⟩
  rw [diag]
  simp only [quad, mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = X.succ
  · subst hi; simp
  · simp [hi]

theorem minkowskiMatrix_eq (m : ℕ) : minkowskiMatrix (m + 1) = diagonal (Fin.cons (-1) fun _ => 1) := by
  unfold minkowskiMatrix
  congr 1
  funext i
  refine Fin.cases (by simp) (fun X => by simp) i

namespace RecordInterval

/-- **In ticks the interval is Minkowski's exactly when the record is synchronised**: the count equals every extent. -/
theorem minkowski_iff (h : RecordInterval T L g) (hT : 0 < T) (hL : ∀ X, 0 < L X) (h0 : g 0 0 = -1) :
    g = minkowskiMatrix (m + 1) ↔ ∀ X, T = L X := by
  have e := h.interval_eq fun X => (hL X).ne'
  rw [h0, neg_neg, one_smul] at e
  rw [e, minkowskiMatrix_eq, diagonal_injective.eq_iff]
  constructor
  · intro hd X
    have := congrFun hd X.succ
    rw [Fin.cons_succ, Fin.cons_succ] at this
    have hp := div_pos hT (hL X)
    exact (div_eq_one_iff_eq (hL X).ne').1 (by nlinarith)
  · intro hs
    congr 1
    funext X
    rw [hs X, div_self (hL X).ne', one_pow]

/-- Such intervals exist, whatever the extents are. -/
theorem of_diagonal {s : Fin m → ℝ} (h : ∀ X, T ^ 2 = s X * L X ^ 2) : RecordInterval T L (diagonal (Fin.cons (-1) s)) where
  symm := isSymm_diagonal _
  blind X v := by
    simp only [quad, mulVec_diagonal, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = X.succ
    · subst hi; simp
    · simp [hi]
  light X := by
    rw [turn, quad_pair (isSymm_diagonal _), diagonal_apply_eq, diagonal_apply_eq, diagonal_apply_ne _ (Fin.succ_ne_zero X).symm,
      Fin.cons_zero, Fin.cons_succ]
    linarith [h X]

/-- Minkowski's is one for every synchronised record. -/
theorem minkowski (T : ℝ) : RecordInterval T (fun _ : Fin m => T) (minkowskiMatrix (m + 1)) :=
  minkowskiMatrix_eq m ▸ of_diagonal fun _ => (one_mul _).symm

end RecordInterval

/-! ## 3. The registrations on a patch -/

section Count

variable {m : ℕ} {L : Fin m → ℕ} [∀ X, NeZero (L X)]

/-- The combinations within `a` steps along `X` and `b` steps along `Y` of `c`. -/
def patch (c : S6b.Phase L) (X Y : Fin m) (a b : ℕ) : Finset (S6b.Phase L) :=
  (range a ×ˢ range b).image fun p => c + p.1 • S6b.axis L X + p.2 • S6b.axis L Y

omit [∀ X, NeZero (L X)] in
/-- A patch within the extents holds `a b` combinations. -/
theorem patch_card (c : S6b.Phase L) {X Y : Fin m} (hXY : X ≠ Y) {a b : ℕ} (ha : a ≤ L X) (hb : b ≤ L Y) :
    (patch c X Y a b).card = a * b := by
  rw [patch, card_image_of_injOn, card_product, card_range, card_range]
  rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' h
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hp'
  have cast : ∀ {Z : Fin m} {k k' : ℕ}, k < L Z → k' < L Z → (k : ZMod (L Z)) = k' → k = k' := fun hk hk' e => by
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at e
  have h1 := congrFun h X
  have h2 := congrFun h Y
  simp only [Pi.add_apply, Pi.smul_apply, S6b.axis, Pi.single_eq_same, Pi.single_eq_of_ne hXY,
    Pi.single_eq_of_ne hXY.symm, smul_zero, add_zero, nsmul_one, add_right_inj] at h1 h2
  exact Prod.ext (cast (hp.1.trans_le ha) (hp'.1.trans_le ha) h1) (cast (hp.2.trans_le hb) (hp'.2.trans_le hb) h2)

/-- In a synchronised record with shared separations all of them are registrations. -/
theorem patch_written {S : Set (S6b.Phase L)} {T : ℕ} (hT : ∀ X, L X = T) (hsh : S6b.SeparationsShared S T)
    {r : S6b.Phase L} (hr : r ∈ S) (c : S6b.Phase L) (X Y : Fin m) (a b : ℕ) : (patch c X Y a b : Set (S6b.Phase L)) ⊆ S :=
  fun _ _ => S6b.all_written hT hsh hr _

end Count

/-! ## 4. The area of a patch -/

/-- The area spanned by two displacements, by the interval `g`. -/
def area (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (u v : Fin (m + 1) → ℝ) : ℝ :=
  √(quad g u * quad g v - (u ⬝ᵥ (g *ᵥ v)) ^ 2)

/-- **The area of a patch of the record**, in ticks. -/
theorem area_eq (h : RecordInterval T L g) (h0 : g 0 0 = -1) (hT : 0 < T) (hL : ∀ X, 0 < L X) {X Y : Fin m} (hXY : X ≠ Y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    area g (Pi.single X.succ a) (Pi.single Y.succ b) = T / L X * (T / L Y) * (a * b) := by
  have e := h.interval_eq fun X => (hL X).ne'
  rw [h0, neg_neg, one_smul] at e
  have hne : X.succ ≠ Y.succ := fun h => hXY (Fin.succ_injective _ h)
  have hX := div_pos hT (hL X)
  have hY := div_pos hT (hL Y)
  rw [area, show quad g (Pi.single X.succ a) * quad g (Pi.single Y.succ b) -
      ((Pi.single X.succ a : Fin (m + 1) → ℝ) ⬝ᵥ (g *ᵥ Pi.single Y.succ b)) ^ 2 =
      (T / L X * (T / L Y) * (a * b)) ^ 2 by
    rw [e]
    simp only [quad, mulVec_diagonal, single_dotProduct, Pi.single_eq_same, Pi.single_eq_of_ne hne, Fin.cons_succ]
    ring]
  exact Real.sqrt_sq (by positivity)

/-- **Area counts registrations exactly when the record is synchronised**, in a record of three or more directions. -/
theorem area_counts_iff (h : RecordInterval T L g) (h0 : g 0 0 = -1) (hT : 0 < T) (hL : ∀ X, 0 < L X) (hm : 3 ≤ m) :
    (∀ X Y : Fin m, X ≠ Y → ∀ a b : ℕ, area g (Pi.single X.succ (a : ℝ)) (Pi.single Y.succ (b : ℝ)) = (a * b : ℕ)) ↔
      ∀ X, T = L X := by
  constructor
  · intro hA
    have p : ∀ X Y : Fin m, X ≠ Y → T / L X * (T / L Y) = 1 := fun X Y hXY => by
      have := hA X Y hXY 1 1
      rw [area_eq h h0 hT hL hXY (by simp) (by simp)] at this
      simpa using this
    intro X
    obtain ⟨Y, hY⟩ := Finset.exists_mem_ne (s := (univ : Finset (Fin m))) (by simp; omega) X
    obtain ⟨Z, hZ, hZX⟩ := Finset.exists_mem_ne (s := (univ : Finset (Fin m)).erase Y) (by simp; omega) X
    have hZY : Z ≠ Y := (mem_erase.1 hZ).1
    have h1 := p X Y hY.2.symm
    have h2 := p X Z hZX.symm
    have h3 := p Y Z hZY.symm
    have hx := div_pos hT (hL X)
    have : (T / L X) ^ 2 = 1 := by
      calc (T / L X) ^ 2 = (T / L X) ^ 2 * (T / L Y * (T / L Z)) := by rw [h3, mul_one]
        _ = (T / L X * (T / L Y)) * (T / L X * (T / L Z)) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
    exact (div_eq_one_iff_eq (hL X).ne').1 (by nlinarith)
  · intro hs X Y hXY a b
    rw [area_eq h h0 hT hL hXY (by positivity) (by positivity), ← hs X, ← hs Y, div_self hT.ne']
    push_cast
    ring

/-- So area counts registrations exactly when the record's interval is Minkowski's. -/
theorem area_counts_iff_minkowski (h : RecordInterval T L g) (h0 : g 0 0 = -1) (hT : 0 < T) (hL : ∀ X, 0 < L X) (hm : 3 ≤ m) :
    (∀ X Y : Fin m, X ≠ Y → ∀ a b : ℕ, area g (Pi.single X.succ (a : ℝ)) (Pi.single Y.succ (b : ℝ)) = (a * b : ℕ)) ↔
      g = minkowskiMatrix (m + 1) :=
  (area_counts_iff h h0 hT hL hm).trans (h.minkowski_iff hT hL h0).symm

/-- With two directions area can count registrations on every patch without synchronisation: `T = 2`, extents `1` and `4`. -/
theorem two_directions_fail : ∃ (T : ℝ) (L : Fin 2 → ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ), RecordInterval T L g ∧ g 0 0 = -1 ∧
    (∀ X Y : Fin 2, X ≠ Y → ∀ a b : ℕ, area g (Pi.single X.succ (a : ℝ)) (Pi.single Y.succ (b : ℝ)) = (a * b : ℕ)) ∧
      ¬ ∀ X, T = L X := by
  have hI : RecordInterval (2 : ℝ) (![1, 4] : Fin 2 → ℝ) (diagonal (Fin.cons (-1) ![4, 1 / 4])) :=
    .of_diagonal fun X => by fin_cases X <;> norm_num
  refine ⟨2, ![1, 4], _, hI, by simp, fun X Y hXY a b => ?_, fun h => by have := h 0; norm_num at this⟩
  rw [area_eq hI (by simp) (by norm_num) (fun X => by fin_cases X <;> norm_num) hXY (by positivity) (by positivity)]
  fin_cases X <;> fin_cases Y <;> simp at hXY ⊢ <;> ring

end

end DimensionalUnification.RecordCone

#print axioms DimensionalUnification.RecordCone.registers_reverse
#print axioms DimensionalUnification.RecordCone.RecordInterval.of_scaling
#print axioms DimensionalUnification.RecordCone.RecordInterval.of_cone
#print axioms DimensionalUnification.RecordCone.RecordInterval.interval_eq
#print axioms DimensionalUnification.RecordCone.RecordInterval.minkowski_iff
#print axioms DimensionalUnification.RecordCone.RecordInterval.minkowski
#print axioms DimensionalUnification.RecordCone.patch_card
#print axioms DimensionalUnification.RecordCone.patch_written
#print axioms DimensionalUnification.RecordCone.area_eq
#print axioms DimensionalUnification.RecordCone.area_counts_iff
#print axioms DimensionalUnification.RecordCone.area_counts_iff_minkowski
#print axioms DimensionalUnification.RecordCone.two_directions_fail
