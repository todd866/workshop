import DimensionalUnification.Hangs.ThreeSlots

/-!
# Two holders, from the prime substrate (premises 0, 4, 6)

`ThreeSlots.Registration` assumes two holders; `EfficientRecord.shape` derives them, but from the pace `9/4`, the exponent of a three-index job.
Here they come from the primes. Prime mode `p` is the unit signal `e^{-i t log p}` (premise 4); `t` is the parameter of the whole's reversible
evolution, not a clock. A registration is exact (premise 0) and its holders share time only as far as they register each other (premise 6), so its
holders share one exact phase at some `t ≠ 0`.

* `pair_aligns`: two distinct primes share an exact phase, at `t = 2π/(log q − log p)`.
* `one_pair_per_t`: at one `t ≠ 0` at most one pair of primes is in phase. Two pairs give
  `(q/p)^b = (s/r)^a` in `ℚ`, against unique factorisation. So three never align (`no_triple_aligns`):
  they only approach alignment (Kronecker), never reach it.
* `Aligned.card_le_two`, `aligned_pair`: a shared-phase set of prime modes has at most two members,
  and two is attained. The record is the third leg: no third prime shares that phase.
* `nine_fourths_of_primes`: `ThreeSlots`'s registration with `two_holders` replaced by prime modes
  in exact phase. Two holders is a conclusion (at most two from the primes, at least two from the
  merging record's summed slot), then three slots and `w = 9/4`. Neither `3` nor `9/4` is an input.

**NAMED HYPOTHESIS** `PrimeRegistration.mode`, `aligned`: each holder is one prime mode, distinct
holders distinct primes, and the holders share one exact phase at some `t ≠ 0`. That a registering
system is a single prime mode (not a combination of modes) is the identification, and is assumed.
The legs-to-slots bridge, the resolutions, `S6b`'s synchronisation and `SeparationsShared` stay as
in `ThreeSlots`. No metric, position, light cone or clock.
-/

namespace DimensionalUnification.PrimePairs

open Complex Finset DimensionalUnification.S6b DimensionalUnification.ThreeSlots

/-- Prime mode `p` at `t` of the whole's reversible evolution. -/
noncomputable def signal (p : ℕ) (t : ℝ) : ℂ := exp (-((t * Real.log p : ℝ) : ℂ) * I)

theorem signal_eq_iff {p q : ℕ} {t : ℝ} :
    signal p t = signal q t ↔ ∃ k : ℤ, t * (Real.log q - Real.log p) = 2 * Real.pi * k := by
  rw [signal, signal, exp_eq_exp_iff_exists_int, mul_sub]
  generalize t * Real.log p = x; generalize t * Real.log q = y
  refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg im h; simp at this; linarith
  · apply Complex.ext <;> simp; linarith

theorem log_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Real.log q - Real.log p ≠ 0 := fun h => hpq <| by
  exact Nat.cast_injective (R := ℝ) (Real.log_injOn_pos (Set.mem_Ioi.2 (Nat.cast_pos.2 hp.pos))
    (Set.mem_Ioi.2 (Nat.cast_pos.2 hq.pos)) (by linarith))

/-- **THEOREM** (pairs align). Two distinct primes share an exact phase at some `t ≠ 0`. -/
theorem pair_aligns {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∃ t : ℝ, t ≠ 0 ∧ signal p t = signal q t := by
  have h := log_ne hp hq hpq
  refine ⟨2 * Real.pi / (Real.log q - Real.log p), div_ne_zero (by positivity) h,
    signal_eq_iff.2 ⟨1, by field_simp; simp⟩⟩

/-- Logs of positive rationals related by integers have valuations related the same way. -/
theorem val_rel {x y : ℚ} (hx : 0 < x) (hy : 0 < y) {a b : ℤ}
    (h : a * Real.log x = b * Real.log y) (ℓ : ℕ) [Fact ℓ.Prime] :
    a * padicValRat ℓ x = b * padicValRat ℓ y := by
  have hxy : x ^ a = y ^ b := Rat.cast_injective (α := ℝ) <| Real.log_injOn_pos
    (Set.mem_Ioi.2 (by rw [Rat.cast_zpow]; exact zpow_pos (Rat.cast_pos.2 hx) a))
    (Set.mem_Ioi.2 (by rw [Rat.cast_zpow]; exact zpow_pos (Rat.cast_pos.2 hy) b))
    (by rw [Rat.cast_zpow, Rat.cast_zpow, Real.log_zpow, Real.log_zpow]; exact h)
  simpa using congrArg (padicValRat ℓ) hxy

theorem val_prime {p ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hp : p.Prime) :
    padicValRat ℓ p = if p = ℓ then 1 else 0 := by
  split_ifs with h
  · subst h; exact padicValRat.self hℓ.out.one_lt
  · rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd fun hd =>
      h ((Nat.prime_dvd_prime_iff_eq hℓ.out hp).1 hd).symm]; simp

/-- **THEOREM**. At one parameter `t ≠ 0`, two pairs of distinct primes in phase are the same pair. -/
theorem one_pair_per_t {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p ≠ q) (hrs : r ≠ s) {t : ℝ} (ht : t ≠ 0) (h1 : signal p t = signal q t)
    (h2 : signal r t = signal s t) : p = r ∨ p = s := by
  by_contra hc; push Not at hc
  obtain ⟨a, ha⟩ := signal_eq_iff.1 h1
  obtain ⟨b, hb⟩ := signal_eq_iff.1 h2
  have := Fact.mk hp
  have pos : ∀ {x : ℕ}, x.Prime → (0 : ℚ) < x := fun hx => by exact_mod_cast hx.pos
  have hv := val_rel (div_pos (pos hq) (pos hp)) (div_pos (pos hs) (pos hr)) (a := b) (b := a)
    (mul_left_cancel₀ ht (by
      push_cast; rw [Real.log_div (by exact_mod_cast hq.ne_zero) (by exact_mod_cast hp.ne_zero),
        Real.log_div (by exact_mod_cast hs.ne_zero) (by exact_mod_cast hr.ne_zero)]
      linear_combination (b : ℝ) * ha - a * hb)) p
  rw [padicValRat.div (pos hq).ne' (pos hp).ne', padicValRat.div (pos hs).ne' (pos hr).ne',
    val_prime hq, val_prime hp, val_prime hs, val_prime hr] at hv
  have hb0 : b = 0 := by simpa [hpq.symm, hc.1.symm, hc.2.symm] using hv
  subst hb0; simp at hb
  exact hb.elim ht fun h => log_ne hr hs hrs (by linarith)

/-- **THEOREM** (triples never align). No three distinct primes share an exact phase at `t ≠ 0`. -/
theorem no_triple_aligns {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) {t : ℝ} (ht : t ≠ 0) :
    ¬ (signal p t = signal q t ∧ signal p t = signal r t) := by
  rintro ⟨h1, h2⟩
  exact (one_pair_per_t hq hp hr hp hpq.symm hpr.symm ht h1.symm h2.symm).elim hqr hpq.symm

/-- A shared-phase registration among a set of prime modes: one exact phase at some `t ≠ 0`. -/
def Aligned (P : Finset ℕ) : Prop :=
  (∀ p ∈ P, p.Prime) ∧ ∃ t : ℝ, t ≠ 0 ∧ ∀ p ∈ P, ∀ q ∈ P, signal p t = signal q t

/-- **THEOREM** (at most two holders). -/
theorem Aligned.card_le_two {P : Finset ℕ} (h : Aligned P) : P.card ≤ 2 := by
  by_contra hc
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := (two_lt_card (s := P)).1 (by omega)
  obtain ⟨hpr', t, ht, hal⟩ := h
  exact no_triple_aligns (hpr' p hp) (hpr' q hq) (hpr' r hr) hpq hpr hqr ht
    ⟨hal p hp q hq, hal p hp r hr⟩

/-- **THEOREM** (two is attained). -/
theorem aligned_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Aligned {p, q} ∧ ({p, q} : Finset ℕ).card = 2 := by
  obtain ⟨t, ht, h⟩ := pair_aligns hp hq hpq
  refine ⟨⟨by simp [hp, hq], t, ht, by simp [h]⟩, card_pair hpq⟩

/-- `ThreeSlots.Registration` with `two_holders` replaced by the NAMED HYPOTHESIS that the holders
are distinct prime modes in exact phase. -/
structure PrimeRegistration (H ι : Type*) [Fintype H] (n : ℕ) extends Exchange H ι n where
  /-- Each holder is one prime mode; distinct holders, distinct primes. -/
  mode : H → ℕ
  mode_inj : Function.Injective mode
  /-- The holders share one exact phase (premises 0 and 6). -/
  aligned : Aligned (univ.image mode)

variable {H ι : Type*} [Fintype H] [DecidableEq H] {n : ℕ}

/-- **THEOREM** (two holders). At most two from the primes; at least two because the merging
record leaves a slot passed between two holders (`ThreeSlots.Exchange.summed_slot`). -/
theorem PrimeRegistration.two_holders (P : PrimeRegistration H ι n) : Fintype.card H = 2 := by
  refine le_antisymm ?_ ?_
  · simpa [card_image_of_injective _ P.mode_inj] using P.aligned.card_le_two
  · obtain ⟨k, hk⟩ := P.summed_slot
    have := card_le_card (show P.reads k ⊆ univ.image some from fun o ho => by
      cases o <;> simp_all)
    rw [P.pair, card_image_of_injective _ (Option.some_injective H), card_univ] at this
    exact this

/-- The `ThreeSlots` registration, its `two_holders` now a theorem. -/
def PrimeRegistration.toRegistration (P : PrimeRegistration H ι n) : Registration H ι n :=
  { P with two_holders := P.two_holders }

/-- **THEOREM** (two holders, three slots, `9/4`, from the primes). No hypothesis names `3`,
`9/4` or the number of holders. One `2` is left: `pair`, a slot is passed between two legs. -/
theorem nine_fourths_of_primes {m : ℕ} [NeZero n] (P : PrimeRegistration H (Fin m) n) (hn : 1 < n)
    (R : SyncRecord (Fin m → ZMod n) m) (same : ∀ x y, R.record x = R.record y ↔ P.record x = P.record y) :
    Fintype.card H = 2 ∧ m = 3 ∧ Real.logb n R.V = 9 / 4 :=
  have h := nine_fourths_of_registration P.toRegistration hn R same
  ⟨P.two_holders, h.1, h.2.1⟩

/-- **THEOREM** (witness). Holders the modes `2` and `3`, the legs, resolutions and record of
`ThreeSlots.witness`: every hypothesis of `nine_fourths_of_primes` holds at `n = s⁴`. -/
theorem witness {s : ℕ} [NeZero s] (hs : 2 ≤ s) :
    ∃ (P : PrimeRegistration Bool (Fin 3) (s ^ 4)) (R : SyncRecord (Fin 3 → ZMod (s ^ 4)) 3),
      univ.image P.mode = {2, 3} ∧ ∀ x y, R.record x = R.record y ↔ P.record x = P.record y := by
  obtain ⟨J, R, -, same⟩ := ThreeSlots.witness hs
  have him : univ.image (fun b : Bool => if b then 3 else 2) = {2, 3} := by decide
  exact ⟨{ J.toExchange with
      mode := fun b => if b then 3 else 2
      mode_inj := by decide
      aligned := him ▸ (aligned_pair Nat.prime_two Nat.prime_three (by norm_num)).1 },
    R, him, same⟩

end DimensionalUnification.PrimePairs

#print axioms DimensionalUnification.PrimePairs.pair_aligns
#print axioms DimensionalUnification.PrimePairs.one_pair_per_t
#print axioms DimensionalUnification.PrimePairs.no_triple_aligns
#print axioms DimensionalUnification.PrimePairs.Aligned.card_le_two
#print axioms DimensionalUnification.PrimePairs.aligned_pair
#print axioms DimensionalUnification.PrimePairs.PrimeRegistration.two_holders
#print axioms DimensionalUnification.PrimePairs.nine_fourths_of_primes
#print axioms DimensionalUnification.PrimePairs.witness
