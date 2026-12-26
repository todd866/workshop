import Mathlib

/-!
# A synchronised record, and its `9/4`

Distilled from `todd866/nine-fourths` (`docs/NINE_FOURTHS.md` §0). Nothing here has a position, a length, a metric, a light cone or
a global clock: only phases, counts and which registrations are written.

**Model.** The readout sends a history to a combination of phases, one along each of `d` directions. Along `X` the phases are the orbit
of one tick `ζ X`, a primitive `L X`-th root of unity, and `L X` is the extent. A registration is a combination that is written; its own
count is its class, the histories it merges. `SyncRecord` is such a record that is synchronised and shares its separations, for any
histories and any number of directions.

1. `count_eq_extent`: a count `T` separates every other phase along a direction by averaging over its own ticks iff `L ∣ T`, and passes
   through distinct phases iff `T ≤ L`; both iff `T = L`. So in a synchronised record every count equals every extent (`extent`): one
   shared step, with no clock.
2. **NAMED HYPOTHESIS** `SeparationsShared` (premise 6 of nine-fourths `docs/ONTOLOGY.md` applied to separation: what a registration
   separates by its own count, it registers and is registered by). Then every combination is written (`all_written`), so `V = T^d` and
   `W = T^(d+1)` (`cover`).
3. `registrations`: for a job with `m` indices, so `n^m` histories, and one direction for each, `V = n^w` with `w = m²/(m + 1)`, and
   `w/(m − w)` is the number of directions. At `m = 3` that is `9/4`.
4. `ofEven`: such records exist. Any readout with equal extents `T` that merges `T` histories every time is one. `ThreeSlots.witness`
   is an example at every scale `n = s⁴`.

**What stays a hypothesis.** `SeparationsShared`; synchronisation (`Separates ∧ NoWinding` for every written registration); one
direction for each index. COMPARISON (not ported): nine-fourths `MutualTicks.not_locked` shows directions carried by distinct primes are
never locked, so they are independent; that does not supply `SeparationsShared` (a visit is a registration only if written).
-/

namespace DimensionalUnification.S6b

open Finset

/-! ## 1. A registration's own count is the extent -/

/-- Averaged over its own `T` ticks, the readout kills the cross term with every other phase. -/
def Separates (ζ : ℂ) (L T : ℕ) : Prop :=
  ∀ m, 0 < m → m < L → ∑ t ∈ range T, (ζ ^ m) ^ t = 0

/-- The `T` phases the registration passes through are distinct. -/
def NoWinding (ζ : ℂ) (T : ℕ) : Prop :=
  Set.InjOn (fun t : ℕ => ζ ^ t) (Set.Iio T)

/-- **THEOREM** (two bounds meet). Separating and not winding iff the count is the extent. -/
theorem count_eq_extent {ζ : ℂ} {L T : ℕ} (hζ : IsPrimitiveRoot ζ L) (hL : 0 < L) (hT : 0 < T) :
    Separates ζ L T ∧ NoWinding ζ T ↔ T = L := by
  have hsep : Separates ζ L T ↔ L ∣ T := by
    refine ⟨fun h => ?_, fun hdvd m hm hmL => ?_⟩
    · rcases Nat.lt_or_ge L 2 with hL2 | hL2
      · obtain rfl : L = 1 := by omega
        exact one_dvd T
      · have h1 := h 1 one_pos (by omega)
        have hne : ζ ≠ 1 := hζ.ne_one (by omega)
        rw [pow_one, geom_sum_eq hne, div_eq_zero_iff] at h1
        rcases h1 with h1 | h1
        · exact (hζ.pow_eq_one_iff_dvd T).1 (sub_eq_zero.1 h1)
        · exact absurd (sub_eq_zero.1 h1) hne
    · have hne : ζ ^ m ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hm.ne' hmL
      rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul,
        (hζ.pow_eq_one_iff_dvd T).2 hdvd, one_pow, sub_self, zero_div]
  have hwind : NoWinding ζ T ↔ T ≤ L := by
    refine ⟨fun h => ?_, fun hle i hi j hj hij =>
      hζ.pow_inj (lt_of_lt_of_le hi hle) (lt_of_lt_of_le hj hle) hij⟩
    by_contra hlt
    have := h (show (0 : ℕ) ∈ Set.Iio T from hT) (show L ∈ Set.Iio T from by
      simp only [Set.mem_Iio]; omega) (by simp [hζ.pow_eq_one])
    omega
  rw [hsep, hwind]
  exact ⟨fun ⟨hd, hle⟩ => le_antisymm hle (Nat.le_of_dvd hT hd), fun h => ⟨h ▸ dvd_rfl, h.le⟩⟩

/-! ## 2. Shared separations: every combination is written -/

variable {d : ℕ} {L : Fin d → ℕ} [∀ X, NeZero (L X)]

/-- Phase combinations: along `X` a power of one tick of order `L X`. -/
abbrev Phase (L : Fin d → ℕ) := (X : Fin d) → ZMod (L X)

/-- One tick along `X` alone. -/
def axis (L : Fin d → ℕ) (X : Fin d) : Phase L := Pi.single X 1

/-- `r` registers `c`: `c` is written and `r`'s own count passes through it along a direction. -/
def Registers (S : Set (Phase L)) (T : ℕ) (r c : Phase L) : Prop :=
  c ∈ S ∧ ∃ X, ∃ m < T, c = r + m • axis L X

/-- **NAMED HYPOTHESIS** (premise 6 applied to separation). Every phase a written registration
separates by its own count `T` is one it registers and is registered by. -/
def SeparationsShared (S : Set (Phase L)) (T : ℕ) : Prop :=
  ∀ r ∈ S, ∀ X, ∀ m, 0 < m → m < T →
    Registers S T r (r + m • axis L X) ∧ Registers S T (r + m • axis L X) r

/-- **THEOREM**. With every extent equal to the count, shared separations write every
combination (one written registration suffices). -/
theorem all_written {S : Set (Phase L)} {T : ℕ} (hT : ∀ X, L X = T) (hsh : SeparationsShared S T)
    {r : Phase L} (hr : r ∈ S) (c : Phase L) : c ∈ S := by
  have step : ∀ X, ∀ c ∈ S, c + axis L X ∈ S := fun X c hc => by
    by_cases h2 : 2 ≤ T
    · simpa using (hsh c hc X 1 one_pos (by omega)).1.1
    · have h1 : L X = 1 := by have := NeZero.ne (L X); have := hT X; omega
      have : axis L X = 0 := by
        ext1 Y; by_cases hY : Y = X
        · subst hY
          have : Subsingleton (ZMod (L Y)) := by rw [h1]; infer_instance
          exact Subsingleton.elim _ _
        · simp [axis, hY]
      simpa [this] using hc
  let M : AddSubmonoid (Phase L) :=
    { carrier := {g | ∀ c ∈ S, c + g ∈ S}
      zero_mem' := fun c hc => by simpa using hc
      add_mem' := fun {_ b} ha hb c hc => by rw [← add_assoc]; exact hb _ (ha c hc) }
  have hsum : c - r = ∑ X, ((c - r) X).val • axis L X := by
    ext1 Y
    rw [Finset.sum_apply, Finset.sum_eq_single Y (fun X _ hXY => by simp [axis, Ne.symm hXY])
      (by simp), Pi.smul_apply, axis, Pi.single_eq_same, nsmul_one, ZMod.natCast_zmod_val]
  have hM : c - r ∈ M := hsum ▸ M.sum_mem fun X _ => M.nsmul_mem (step X) _
  simpa using hM r hr

/-- With equal extents, all the combinations together share their separations: a phase comes back after `T` steps. -/
theorem shared_univ {d T : ℕ} [NeZero T] : SeparationsShared (Set.univ : Set (Phase fun _ : Fin d => T)) T := fun r _ X m _ hm => by
  have : T • axis (fun _ : Fin d => T) X = 0 := by
    ext1 Y; by_cases h : Y = X
    · subst h; simp [axis]
    · simp [axis, h]
  refine ⟨⟨trivial, X, m, hm, rfl⟩, trivial, X, T - m, by omega, ?_⟩
  rw [add_assoc, ← add_nsmul, Nat.add_sub_cancel' hm.le, this, add_zero]

/-! ## 3. The record -/

/-- **A synchronised record** of the histories `H`, with `d` directions. It writes every phase that its counts pass through. -/
structure SyncRecord (H : Type*) [Fintype H] (d : ℕ) where
  /-- The extent of each direction. -/
  L : Fin d → ℕ
  [L_ne : ∀ X, NeZero (L X)]
  record : H → Phase L
  ζ : Fin d → ℂ
  root : ∀ X, IsPrimitiveRoot (ζ X) (L X)
  /-- Along each direction, a registration's own count separates the phases and does not wind. -/
  sync : ∀ a ∈ univ.image record, ∀ X,
    Separates (ζ X) (L X) (univ.filter (record · = a)).card ∧ NoWinding (ζ X) (univ.filter (record · = a)).card
  r : Phase L
  written : r ∈ univ.image record
  /-- Every phase that a registration's own count passes through is written. -/
  shared : SeparationsShared (univ.image record : Set (Phase L)) (univ.filter (record · = r)).card

attribute [instance] SyncRecord.L_ne

namespace SyncRecord

variable {H : Type*} [Fintype H] {d : ℕ} (R : SyncRecord H d)

/-- How many registrations it holds. -/
def V : ℕ := (univ.image R.record).card

/-- The count of a registration: how many histories leave it. -/
def T : ℕ := (univ.filter (R.record · = R.r)).card

variable {R} in
/-- **Every count is every extent.** -/
theorem extent {c : Phase R.L} (hc : c ∈ univ.image R.record) (X : Fin d) : (univ.filter (R.record · = c)).card = R.L X := by
  obtain ⟨x, -, hx⟩ := mem_image.1 hc
  exact (count_eq_extent (R.root X) (NeZero.pos _) (card_pos.2 ⟨x, by simp [hx]⟩)).1 (R.sync c hc X)

theorem positive : (0 : ℝ) < R.T ∧ ∀ X, (0 : ℝ) < R.L X := by
  obtain ⟨x, -, hx⟩ := mem_image.1 R.written
  exact ⟨Nat.cast_pos.2 (card_pos.2 ⟨x, by simp [hx]⟩), fun X => Nat.cast_pos.2 (NeZero.pos _)⟩

/-- **THEOREM** (isotropy). It has `V = T^d` registrations, of `T^(d+1)` histories. -/
theorem cover (hd : 0 < d) : R.V = R.T ^ d ∧ Fintype.card H = R.T ^ (d + 1) := by
  have hu : univ.image R.record = univ := eq_univ_of_forall fun c =>
    mem_coe.1 (all_written (fun X => (extent R.written X).symm) R.shared R.written c)
  have hV : R.V = R.T ^ d := by
    rw [V, hu, card_univ, Fintype.card_pi]
    simp only [ZMod.card, ← extent R.written, prod_const, card_univ, Fintype.card_fin, T]
  refine ⟨hV, ?_⟩
  rw [← card_univ, card_eq_sum_card_image R.record univ, sum_congr rfl fun c hc =>
    (extent hc ⟨0, hd⟩).trans (extent R.written ⟨0, hd⟩).symm, sum_const, smul_eq_mul, pow_succ, ← hV]
  rfl

end SyncRecord

/-! ## 4. The exponent -/

/-- **THEOREM**. Cells `V = n^w`, `V = T^d`, `V T = n^m` with `n > 1`, `T > 0`:
`w = m d/(d + 1)`. -/
theorem exponent {n V T m w : ℝ} {d : ℕ} (hn : 1 < n) (hT : 0 < T) (hV : V = n ^ w)
    (iso : V = T ^ d) (cov : V * T = n ^ m) : w = m * d / (d + 1) := by
  have hn0 : 0 < n := by linarith
  have hTeq : T = n ^ (m - w) := by
    rw [Real.rpow_sub hn0, ← cov, hV]; field_simp
  have key : n ^ w = n ^ ((m - w) * d) := by
    rw [← hV, iso, hTeq, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
  have hw : w = (m - w) * d :=
    le_antisymm ((Real.rpow_le_rpow_left_iff hn).1 key.le)
      ((Real.rpow_le_rpow_left_iff hn).1 key.ge)
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  field_simp
  linarith

namespace SyncRecord

/-- **THEOREM** (`9/4` from synchronisation). The histories of a job with `m` indices, and one direction for each. The record holds `n^w`
registrations with `w = m²/(m + 1)`, and `w/(m − w)` is the number of directions. -/
theorem registrations {m n : ℕ} [NeZero n] (R : SyncRecord (Fin m → ZMod n) m) (hm : 0 < m) (hn : 1 < n) :
    Real.logb n R.V = m * m / (m + 1) ∧ (m : ℝ) = Real.logb n R.V / (m - Real.logb n R.V) := by
  obtain ⟨hV, hW⟩ := R.cover hm
  have hT := R.positive.1
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hw := exponent (n := n) (V := R.V) (T := R.T) (m := m) (d := m) hn1 hT
    (Real.rpow_logb (by linarith) hn1.ne' (by rw [hV]; push_cast; positivity)).symm (by exact_mod_cast hV) (by
      rw [Real.rpow_natCast, hV]; norm_cast
      rw [← pow_succ, ← hW, Fintype.card_fun, ZMod.card, Fintype.card_fin])
  refine ⟨hw, ?_⟩
  rw [hw]
  have : (0 : ℝ) < m + 1 := by positivity
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

/-! ## 5. Such records exist -/

variable {H : Type*} [Fintype H] {d : ℕ}

theorem even_onto {T : ℕ} [NeZero T] {φ : H → Phase fun _ : Fin d => T} (h : ∀ c, (univ.filter (φ · = c)).card = T) :
    univ.image φ = univ := eq_univ_of_forall fun c => by
  obtain ⟨x, hx⟩ := card_pos.1 (h c ▸ NeZero.pos T)
  exact mem_image.2 ⟨x, mem_univ _, (mem_filter.1 hx).2⟩

/-- **A readout with equal extents that merges as many histories every time.** It is synchronised, and shares its separations. -/
noncomputable def ofEven {T : ℕ} [NeZero T] (φ : H → Phase fun _ : Fin d => T) (h : ∀ c, (univ.filter (φ · = c)).card = T) :
    SyncRecord H d where
  L := fun _ => T
  record := φ
  ζ := fun _ => Complex.exp (2 * Real.pi * Complex.I / T)
  root := fun _ => Complex.isPrimitiveRoot_exp _ (NeZero.ne _)
  sync := fun a _ _ => by
    rw [h a]; exact (count_eq_extent (Complex.isPrimitiveRoot_exp _ (NeZero.ne _)) (NeZero.pos T) (NeZero.pos T)).2 rfl
  r := 0
  written := even_onto h ▸ mem_univ _
  shared := by rw [h 0, even_onto h, coe_univ]; exact shared_univ

end SyncRecord

end DimensionalUnification.S6b
