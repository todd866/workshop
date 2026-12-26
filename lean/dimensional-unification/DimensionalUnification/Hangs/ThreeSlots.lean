import DimensionalUnification.Hangs.IsotropyFromSync

/-!
# Three index slots, from a registration between two holders

`S6b.SyncRecord.registrations` is about a job with `m` indices. At `m = 3` it gives `9/4`. Here the `3`
is counted. Two counts are kept apart:

* **legs**: the parties of one registration. `Registration` names them: two holders (`some h`,
  `Fintype.card H = 2`) and the one record (`none`), so `2 + 1` legs. This is a NAMED HYPOTHESIS,
  not derived from premises 0 and 6, and nothing about bilinear maps or rank-one terms is used.
* **slots**: the index slots of a history, what `S6b` needs (`W = n^m`). The bridge from legs to
  slots is NAMED too: each slot is passed between exactly two legs (`pair`), and two slots read by
  the same legs are one slot (`bundled`). So a slot is a pair of legs, and there are at most
  `choose 3 2 = 3` (`card_eq_three`, upper half).

**Resolution.** The record reads slot `i` at a resolution `res i ∣ n` (the index modulo `res i`):
in full (`res i = n`) exactly on the slots it is a leg of (`carried`). A record that merges needs a
slot read below full resolution (`summed_slot`), not an unread one; that slot is the holders' pair,
and the record reading each holder (`each_holder`) gives the two holder-record pairs, so `m = 3`.

**The join.** `S6b`'s readout `φ` and the record leg are two readings of one object, the job's
histories `Fin m → ZMod n`, before any readout: they are joined when they merge the same histories
(`φ x = φ y ↔ J.record x = J.record y`), with no map from one record to the other assumed.
`nine_fourths_of_registration` then gives `w = 9/4` and forces the resolutions: the two carried
slots in full, the summed slot at `n^{1/4}`. So a record that reads every slot modulo `s³` of `s⁴` is not
the record of any registration; `witness` is (`n = s⁴`, slots read modulo `s`, `s⁴`, `s⁴`).

**Not derived, and trivial where said.** Once the legs are `2 + 1` and a slot is a pair of legs, the
count is the number of edges of a triangle. `summed_slot` is immediate from `carried`. `S6b`'s
hypotheses see only how many histories each registration merges, so its directions are not slots:
in `witness` no direction reads one slot, and `d = m` is a count only. No metric, position or clock.
-/

namespace DimensionalUnification.ThreeSlots

open Finset DimensionalUnification.S6b

/-- **NAMED HYPOTHESIS** (one registration, with any number of holders). Legs `Option H`: `none` is the
record, `some h` the holder `h`; `reads i` is the set of legs that carry slot `i`; histories are
`ι → ZMod n`; the record reads slot `i` modulo `res i`. -/
structure Exchange (H ι : Type*) (n : ℕ) where
  reads : ι → Finset (Option H)
  res : ι → ℕ
  res_dvd : ∀ i, res i ∣ n
  /-- Legs to slots: a slot is passed between exactly two legs. -/
  pair : ∀ i, (reads i).card = 2
  /-- Legs to slots: slots carried by the same legs are one slot. -/
  bundled : Function.Injective reads
  /-- The record reads in full exactly the slots it is a leg of. -/
  carried : ∀ i, none ∈ reads i ↔ res i = n
  /-- The record reads each holder (premise 6: mutual registration). -/
  each_holder : ∀ h, ∃ i, some h ∈ reads i ∧ none ∈ reads i
  /-- The record merges: two histories leave the same record. -/
  merges : ∃ x y : ι → ZMod n, x ≠ y ∧
    ∀ i, ZMod.castHom (res_dvd i) (ZMod (res i)) (x i) = ZMod.castHom (res_dvd i) _ (y i)

/-- **NAMED HYPOTHESIS**. A registration is between two holders. -/
structure Registration (H ι : Type*) [Fintype H] (n : ℕ) extends Exchange H ι n where
  two_holders : Fintype.card H = 2

variable {H ι : Type*} {n : ℕ}

/-- The record leg: each slot modulo its resolution. -/
def Exchange.record (J : Exchange H ι n) (x : ι → ZMod n) : (i : ι) → ZMod (J.res i) :=
  fun i => ZMod.castHom (J.res_dvd i) _ (x i)

instance Exchange.neZero_res [NeZero n] (J : Exchange H ι n) (i : ι) : NeZero (J.res i) :=
  ⟨fun h => NeZero.ne n (Nat.eq_zero_of_zero_dvd (h ▸ J.res_dvd i))⟩

/-- **THEOREM** (lower bound's source). A merging record reads some slot below full resolution,
so leaves a slot it is not a leg of. -/
theorem Exchange.summed_slot (J : Exchange H ι n) : ∃ i, none ∉ J.reads i := by
  obtain ⟨x, y, hxy, h⟩ := J.merges
  by_contra hall
  simp only [not_exists, not_not] at hall
  refine hxy (funext fun i => ?_)
  have hi := h i
  revert hi
  generalize J.res_dvd i = hd
  generalize hr : J.res i = r at hd ⊢
  have hrn := (J.carried i).1 (hall i)
  rw [hr] at hrn
  subst hrn
  simp [Subsingleton.elim (ZMod.castHom hd (ZMod n)) (RingHom.id _)]

variable [Fintype H]

/-- The three slots: one summed, one per holder with the record, all distinct. -/
theorem Registration.slots [DecidableEq H] (J : Registration H ι n) :
    ∃ k i₀ i₁, none ∉ J.reads k ∧ none ∈ J.reads i₀ ∧ none ∈ J.reads i₁ ∧
      i₀ ≠ i₁ ∧ k ≠ i₀ ∧ k ≠ i₁ := by
  classical
  obtain ⟨h₀, h₁, hne, -⟩ := card_eq_two.1 (by rw [card_univ, J.two_holders] :
    (univ : Finset H).card = 2)
  obtain ⟨k, hk⟩ := J.summed_slot
  obtain ⟨i₀, a₀, b₀⟩ := J.each_holder h₀
  obtain ⟨i₁, a₁, b₁⟩ := J.each_holder h₁
  refine ⟨k, i₀, i₁, hk, b₀, b₁, ?_, by rintro rfl; exact hk b₀, by rintro rfl; exact hk b₁⟩
  rintro rfl
  have hsub : ({none, some h₀, some h₁} : Finset (Option H)) ⊆ J.reads i₀ := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have := card_le_card hsub
  rw [J.pair, card_insert_of_notMem (by simp), card_pair (by simpa using hne)] at this
  omega

/-- **THEOREM** (`m = 3`). A registration between two holders has exactly three index slots. -/
theorem Registration.card_eq_three [DecidableEq H] [Fintype ι] (J : Registration H ι n) :
    Fintype.card ι = 3 := by
  refine le_antisymm ?_ ?_
  · have := card_le_card_of_injOn J.reads (s := univ)
      (t := (univ : Finset (Option H)).powersetCard 2)
      (fun i _ => by simp [mem_powersetCard, J.pair i]) J.bundled.injOn
    simpa [card_powersetCard, J.two_holders] using this
  · classical
    obtain ⟨k, i₀, i₁, -, -, -, h01, hk0, hk1⟩ := J.slots
    calc 3 = ({k, i₀, i₁} : Finset ι).card := by
          rw [card_insert_of_notMem (by simp [hk0, hk1]), card_pair h01]
      _ ≤ Fintype.card ι := card_le_univ _

/-- **THEOREM** (one object, `9/4`, resolutions). `R` and the record leg read the job's histories
and merge the same ones. Then, for a synchronised `R` with one direction for each slot: three slots,
`w = 9/4`, and the record reads two slots in full and the summed slot at `n^{1/4}`. -/
theorem nine_fourths_of_registration [DecidableEq H] {m : ℕ} [NeZero n]
    (J : Registration H (Fin m) n) (hn : 1 < n) (R : SyncRecord (Fin m → ZMod n) m)
    (same : ∀ x y, R.record x = R.record y ↔ J.record x = J.record y) :
    m = 3 ∧ Real.logb n R.V = 9 / 4 ∧ ∃ k, J.res k ^ 4 = n ∧ ∀ i ≠ k, J.res i = n := by
  have h3 : m = 3 := by simpa using J.card_eq_three
  have hw := (R.registrations (by omega) hn).1
  obtain ⟨hV, hW⟩ := R.cover (by omega)
  subst h3
  refine ⟨rfl, by rw [hw]; norm_num, ?_⟩
  -- `R` is the record up to relabelling its values, so it writes `∏ res` registrations
  have hsurj : Function.Surjective J.record := fun c =>
    ⟨fun i => (ZMod.castHom_surjective (J.res_dvd i) (c i)).choose,
      funext fun i => (ZMod.castHom_surjective (J.res_dvd i) (c i)).choose_spec⟩
  have hg : R.record = (R.record ∘ Function.surjInv hsurj) ∘ J.record := funext fun x =>
    (same _ _).2 (Function.surjInv_eq hsurj _).symm
  have hginj : Function.Injective (R.record ∘ Function.surjInv hsurj) := fun a b hab => by
    simpa [Function.surjInv_eq hsurj] using (same _ _).1 hab
  have hVr : R.V = ∏ i, J.res i := by
    rw [SyncRecord.V, hg, ← image_image, card_image_of_injective _ hginj, image_univ_of_surjective hsurj,
      card_univ, Fintype.card_pi]
    simp only [ZMod.card]
  obtain ⟨k, i₀, i₁, hk, b₀, b₁, h01, hk0, hk1⟩ := J.slots
  have h3 : ∀ k i₀ i₁ i : Fin 3, i₀ ≠ i₁ → k ≠ i₀ → k ≠ i₁ → i ≠ k → i = i₀ ∨ i = i₁ := by
    decide
  have hfull : ∀ i ≠ k, J.res i = n := fun i hi => by
    rcases h3 k i₀ i₁ i h01 hk0 hk1 hi with rfl | rfl
    exacts [(J.carried _).1 b₀, (J.carried _).1 b₁]
  have hp : ∏ i, J.res i = J.res k * n ^ 2 := by
    rw [← mul_prod_erase univ _ (mem_univ k),
      prod_congr rfl fun i hi => hfull i (ne_of_mem_erase hi),
      prod_const, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hW
  refine ⟨k, Nat.eq_of_mul_eq_mul_right (by positivity : 0 < n ^ 8) ?_, hfull⟩
  calc J.res k ^ 4 * n ^ 8 = (J.res k * n ^ 2) ^ 4 := by ring
    _ = (n ^ 3) ^ 3 := by rw [← hp, ← hVr, hV, hW]; ring
    _ = n * n ^ 8 := by ring

/-- **THEOREM** (witness). At `n = s⁴`, `s ≥ 2`: a registration whose record reads the holders'
slot modulo `s` and the two holder-record slots in full, and a synchronised record that merges the
same histories. -/
theorem witness {s : ℕ} [NeZero s] (hs : 2 ≤ s) :
    ∃ (J : Registration Bool (Fin 3) (s ^ 4)) (R : SyncRecord (Fin 3 → ZMod (s ^ 4)) 3),
      J.res = ![s, s ^ 4, s ^ 4] ∧ ∀ x y, R.record x = R.record y ↔ J.record x = J.record y := by
  have hlt : s < s ^ 4 := by
    calc s = s ^ 1 := (pow_one s).symm
      _ < s ^ 4 := Nat.pow_lt_pow_right (by omega) (by norm_num)
  have hne : (0 : Fin 3 → ZMod (s ^ 4)) ≠ Pi.single 0 (s : ZMod (s ^ 4)) := fun h => by
    have := congrFun h 0
    simp only [Pi.zero_apply, Pi.single_eq_same] at this
    exact absurd (Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff _ _).1 this.symm))
      (not_le.2 hlt)
  have hdvd : ∀ i, ![s, s ^ 4, s ^ 4] i ∣ s ^ 4 := by intro i; fin_cases i <;> simp
  obtain ⟨J, hJ⟩ : ∃ J : Registration Bool (Fin 3) (s ^ 4), J.res = ![s, s ^ 4, s ^ 4] :=
    ⟨{ reads := ![{some false, some true}, {some false, none}, {some true, none}]
       res := ![s, s ^ 4, s ^ 4]
       res_dvd := hdvd
       two_holders := rfl, pair := by decide, bundled := by decide, each_holder := by decide
       carried := fun i => by fin_cases i <;> simp [hlt.ne]
       merges := ⟨0, Pi.single 0 (s : ZMod (s ^ 4)), hne, fun i => by
         rw [Pi.zero_apply, map_zero]
         by_cases hi : i = 0
         · subst hi; rw [Pi.single_eq_same, map_natCast]; exact (ZMod.natCast_self s).symm
         · rw [Pi.single_eq_of_ne hi, map_zero]⟩ },
      rfl⟩
  -- permuteModes the record's values as phases: both have `s⁹`
  have hcard : Fintype.card ((i : Fin 3) → ZMod (J.res i)) =
      Fintype.card (Phase (fun _ : Fin 3 => s ^ 3)) := by
    simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin, hJ,
      Fin.prod_univ_three]
    simp; ring
  let e := Fintype.equivOfCardEq hcard
  have hsurj : Function.Surjective (e ∘ J.record) := e.surjective.comp fun c =>
    ⟨fun i => (ZMod.castHom_surjective (J.res_dvd i) (c i)).choose,
      funext fun i => (ZMod.castHom_surjective (J.res_dvd i) (c i)).choose_spec⟩
  have hu : univ.image (e ∘ J.record) = univ := image_univ_of_surjective hsurj
  -- every class is the class of `0` moved, so all classes are equal: `s¹²/s⁹ = s³`
  have hmove : ∀ c, (univ.filter ((e ∘ J.record) · = c)).card =
      (univ.filter ((e ∘ J.record) · = (e ∘ J.record) 0)).card := fun c => by
    obtain ⟨x₀, rfl⟩ := hsurj c
    refine card_nbij' (· - x₀) (· + x₀) ?_ ?_ ?_ ?_ <;> intro x hx <;>
      simp_all [Exchange.record, funext_iff, e.injective.eq_iff, -ZMod.castHom_apply, map_sub,
        map_add]
  have hcls : ∀ c, (univ.filter ((e ∘ J.record) · = c)).card = s ^ 3 := fun c => by
    have hH := card_eq_sum_card_image (e ∘ J.record) univ
    rw [hu, sum_congr rfl fun c _ => hmove c, sum_const, card_univ, card_univ,
      Fintype.card_pi, Fintype.card_pi] at hH
    simp only [ZMod.card, prod_const, card_univ, Fintype.card_fin, smul_eq_mul] at hH
    rw [hmove c]
    refine Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (s ^ 3) ^ 3) ?_
    rw [← hH]; ring
  exact ⟨J, .ofEven (e ∘ J.record) hcls, hJ, fun x y => e.injective.eq_iff⟩

end DimensionalUnification.ThreeSlots

#print axioms DimensionalUnification.ThreeSlots.Exchange.summed_slot
#print axioms DimensionalUnification.ThreeSlots.Registration.card_eq_three
#print axioms DimensionalUnification.ThreeSlots.nine_fourths_of_registration
#print axioms DimensionalUnification.ThreeSlots.witness
