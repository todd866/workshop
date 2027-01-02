import DimensionalUnification.Hangs.ModeGame

/-!
# Why large pockets win: defence has a fixed price

A pocket is a set of modes of the whole that carry one pattern between them. A rival takes any `m` of its modes, whichever it likes. The pattern
survives if the modes that are left always settle it. There is no clock here, only which modes are taken.

The programme takes it that a large pocket competes better for substrate. This file derives why.

## Theorems

* `card_le`, `price_exact`: a pocket of `s` modes with `q` values each keeps exactly `q ^ (s - m)` patterns at best. **It gives up `m` modes'
  worth, whatever its size.** To reach that, every mode is joined to every other (`spread`).
* `small_holds_nothing`: a pocket of `m` modes or fewer keeps nothing.
* `one_more`: one more mode is worth a whole mode to a pocket past that threshold, and nothing to one below it.
* `joining_saves`, `one_pocket_best`: joining two pockets past the threshold saves one defence, and no division of the modes beats one pocket.
* `apart_each_pays`, `apart_le`: pockets that aren't joined each pay in full, so the saving comes from the joining and not from the number of modes.
* `share_tendsto`: the share that goes to defence falls to nothing as the pocket grows.
* `bill_le`: what the probes delete, which has to be paid for, is at most `m log q` for a pocket of any size.
* `joining_pays_iff`: if a larger pocket has more modes within reach, joining pays exactly when that part grows more slowly than the pocket.
* `unknown_place`: if the rival doesn't say which modes it changed, `m` becomes `2 m`.

## Assumed

* The rival reaches `m` modes of any pocket it likes. The number doesn't grow with the pocket, except in `joining_pays_iff`.
* A mode has at least as many values as the pocket has modes, for `price_exact`. An oscillator's phase has no limit to its values, only to how
  finely it is read. `card_le` and everything in section 3 needs no such thing.
* Something outside the pocket pays to put the pattern back. `bill_le` says what has been deleted, and `Upkeep.work_eq` prices it.

## Readings

* Joining every mode to every other is what makes a pocket hard to disturb (premise 44). This is that premise with its price.
* A pocket has to be past a threshold before growing helps it at all. So small pockets come to nothing, and a first pocket has to come about by chance.

## Not shown

How a pocket comes to be joined this way, or how fast a large one grows. `PrimePocket` gives the relations that do it in the prime whole, and builds them from
a lock for one lost mode. For more than one, building them from locks is open.

## Sources

`card_le` is the Singleton bound (1964) and `spread` is the code of Reed and Solomon (1960). The reading as a contest for modes is ours.
-/

namespace DimensionalUnification.FixedPrice

open DimensionalUnification.S0 DimensionalUnification.S1 DimensionalUnification.Upkeep DimensionalUnification.ModeGame
open scoped BigOperators

/-! ## 1. Patterns that survive `m` probes -/

section Survive

variable {ι G X : Type*} [Fintype ι]

/-- Each pattern is written across the modes. It survives `m` probes if the modes that are left always tell which pattern it was, whichever
`m` were taken. -/
def Survives (m : ℕ) (write : X → ι → G) : Prop :=
  ∀ A : Finset ι, Fintype.card ι ≤ A.card + m → ∀ x y, (∀ i ∈ A, write x i = write y i) → x = y

/-- **The price.** With `q` values a mode, at most `q ^ (s - m)` patterns survive in a pocket of `s` modes. -/
theorem card_le [Fintype G] [Fintype X] {m : ℕ} {write : X → ι → G} (h : Survives m write) :
    Fintype.card X ≤ Fintype.card G ^ (Fintype.card ι - m) := by
  classical
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := Fintype.card ι - m) (by simp)
  have hinj : Function.Injective fun (x : X) (i : A) => write x i := fun x y hxy =>
    h A (by omega) x y fun i hi => congrFun hxy ⟨i, hi⟩
  have := Fintype.card_le_of_injective _ hinj
  rwa [Fintype.card_fun, Fintype.card_coe, hA] at this

/-- **A small pocket holds nothing.** If a rival can take every mode of it, one pattern is all it can have. -/
theorem small_holds_nothing [Fintype G] [Fintype X] {m : ℕ} {write : X → ι → G} (h : Survives m write) (hs : Fintype.card ι ≤ m) :
    Fintype.card X ≤ 1 := by
  have := card_le h
  rwa [Nat.sub_eq_zero_of_le hs, pow_zero] at this

/-- **If the rival doesn't say which modes it changed, the price is double.** A pattern that survives `2 m` known losses is still settled by what is
read after any `m` unknown changes. -/
theorem unknown_place [DecidableEq ι] {m : ℕ} {write : X → ι → G} (h : Survives (2 * m) write) (z : ι → G) {x y : X} {A C : Finset ι}
    (hA : Fintype.card ι ≤ A.card + m) (hC : Fintype.card ι ≤ C.card + m) (hx : ∀ i ∈ A, write x i = z i) (hy : ∀ i ∈ C, write y i = z i) :
    x = y := by
  refine h (A ∩ C) ?_ x y fun i hi => (hx i (Finset.mem_of_mem_inter_left hi)).trans (hy i (Finset.mem_of_mem_inter_right hi)).symm
  have h1 := Finset.card_union_add_card_inter A C
  have h2 := Finset.card_le_univ (A ∪ C)
  omega

end Survive

/-! ## 2. Joined through all its modes, a pocket pays no more than that -/

section Reach

variable {ι F : Type*} [Fintype ι] [Field F]

open Polynomial in
/-- A pattern as a polynomial. Every mode carries its value at a point of its own, so every mode is joined to every other. -/
noncomputable def poly {r : ℕ} (x : Fin r → F) : F[X] := ∑ j : Fin r, C (x j) * X ^ (j : ℕ)

theorem poly_coeff {r : ℕ} (x : Fin r → F) (j : Fin r) : (poly x).coeff j = x j := by
  simp [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj]

theorem poly_degree {r : ℕ} (x : Fin r → F) : (poly x).degree < r := Polynomial.degree_sum_fin_lt x

noncomputable def spread (e : ι ↪ F) {r : ℕ} (x : Fin r → F) (i : ι) : F := (poly x).eval (e i)

theorem spread_survives (e : ι ↪ F) (m : ℕ) : Survives m (spread e (r := Fintype.card ι - m)) := by
  intro A hA x y h
  have hd : ∀ z : Fin (Fintype.card ι - m) → F, (poly z).degree < (A.card : WithBot ℕ) := fun z =>
    (poly_degree z).trans_le (by exact_mod_cast Nat.sub_le_iff_le_add.2 hA)
  have := Polynomial.eq_of_degrees_lt_of_eval_index_eq A (v := e) e.injective.injOn (hd x) (hd y) h
  funext j
  rw [← poly_coeff x j, this, poly_coeff]

/-- **The price is exact.** A pocket of `s` modes, each with at least `s` values, keeps `q ^ (s - m)` patterns through any `m` probes and no
more. So it gives up `m` modes' worth, whatever its size. -/
theorem price_exact [Fintype F] (m : ℕ) (hs : Fintype.card ι ≤ Fintype.card F) :
    IsGreatest {N : ℕ | ∃ write : Fin N → ι → F, Survives m write} (Fintype.card F ^ (Fintype.card ι - m)) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
    have hc : Fintype.card (Fin (Fintype.card ι - m) → F) = Fintype.card F ^ (Fintype.card ι - m) := by simp
    refine ⟨fun k => spread e ((Fintype.equivFinOfCardEq hc).symm k), fun A hA x y h => ?_⟩
    exact (Fintype.equivFinOfCardEq hc).symm.injective (spread_survives e m A hA _ _ h)
  · rintro N ⟨write, h⟩
    simpa using card_le h

end Reach

/-! ## 3. Why large pockets do better -/

section Size

/-- What a pocket of `s` modes keeps through `m` probes, in modes' worth. -/
def keeps (m s : ℕ) : ℕ := s - m

/-- **One more mode is worth a whole mode to a pocket past the threshold, and nothing below it.** -/
theorem one_more (m s : ℕ) : keeps m (s + 1) - keeps m s = if m ≤ s then 1 else 0 := by
  unfold keeps; split_ifs <;> omega

/-- **Joining saves one defence.** Two pockets past the threshold keep `m` more modes' worth together than apart. -/
theorem joining_saves {m s t : ℕ} (hs : m ≤ s) (ht : m ≤ t) : keeps m (s + t) = keeps m s + keeps m t + m := by
  unfold keeps; omega

/-- Of all the ways to divide modes into pockets, none keeps more than one pocket of them all. -/
theorem one_pocket_best {β : Type*} (B : Finset β) (size : β → ℕ) (m : ℕ) : ∑ b ∈ B, keeps m (size b) ≤ keeps m (∑ b ∈ B, size b) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert b B hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb]; unfold keeps at *; omega

/-- If a larger pocket has more modes exposed, `e s` of `s`, then joining pays exactly when the exposed part grows more slowly than the pocket. -/
theorem joining_pays_iff {e : ℕ → ℕ} {s t : ℕ} (hs : e s ≤ s) (ht : e t ≤ t) (hst : e (s + t) ≤ s + t) :
    keeps (e s) s + keeps (e t) t < keeps (e (s + t)) (s + t) ↔ e (s + t) < e s + e t := by
  unfold keeps; omega

/-- **The share that goes to defence falls to nothing** as the pocket grows. -/
theorem share_tendsto (m : ℕ) : Filter.Tendsto (fun s : ℕ => (keeps m s : ℝ) / s) Filter.atTop (nhds 1) := by
  have h : Filter.Tendsto (fun s : ℕ => 1 - (m : ℝ) / s) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (m + 1)] with s hs
  have h0 : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  rw [keeps, Nat.cast_sub (by omega), sub_div, div_self h0]

variable {β : Type*} [Fintype β] [DecidableEq β] {κ X : β → Type*} [∀ b, Fintype (κ b)] [∀ b, Nonempty (X b)] {G : Type*}

/-- **Pockets that aren't joined each pay in full.** If every pocket writes its own pattern in its own modes, and all of it survives `m` probes
placed anywhere, then each pocket survives `m` probes by itself. -/
theorem apart_each_pays {m : ℕ} (write : ∀ b, X b → κ b → G)
    (h : Survives m fun (x : ∀ b, X b) (i : Σ b, κ b) => write i.1 (x i.1) i.2) (b : β) : Survives m (write b) := by
  classical
  intro A hA x y hxy
  let z : ∀ b, X b := fun _ => Classical.arbitrary _
  have hcard : ((Finset.univ : Finset β).sigma fun c => if hc : c = b then hc ▸ A else Finset.univ).card =
      A.card + ∑ c ∈ Finset.univ.erase b, Fintype.card (κ c) := by
    rw [Finset.card_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun c hc => by simp [Finset.ne_of_mem_erase hc]
  have := h ((Finset.univ : Finset β).sigma fun c => if hc : c = b then hc ▸ A else Finset.univ) (by
    rw [hcard, Fintype.card_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]; omega)
    (Function.update z b x) (Function.update z b y) (by
      rintro ⟨c, i⟩ hi
      by_cases hc : c = b
      · subst hc
        simpa using hxy i (by simpa using hi)
      · simp [hc])
  simpa using congrFun this b

/-- So together they keep at most what the pockets keep one by one. -/
theorem apart_le [∀ b, Fintype (X b)] [Fintype G] {m : ℕ} (write : ∀ b, X b → κ b → G)
    (h : Survives m fun (x : ∀ b, X b) (i : Σ b, κ b) => write i.1 (x i.1) i.2) :
    Fintype.card (∀ b, X b) ≤ Fintype.card G ^ ∑ b, keeps m (Fintype.card (κ b)) := by
  rw [Fintype.card_pi, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun b _ => card_le (apart_each_pays write h b)

end Size

/-! ## 4. The bill is the same whatever the size -/

section Bill

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- A pattern written in the modes holds `log q` a mode, however the modes are joined to one another in the writing. -/
theorem holds_pattern (y : ι → G) (A : Finset ι) :
    holds (flat ι G) (fresh fun i => ProbDist.pointMass (y i)) A = A.card * Real.log (Fintype.card G) := by
  rw [holds_fresh _ flat_pos, Finset.sum_congr rfl (g := fun _ => Real.log (Fintype.card G)), Finset.sum_const, nsmul_eq_mul]
  intro i _
  rw [relEntropy, Finset.sum_eq_single (y i)]
  · simp [ProbDist.pointMass, flat, ProbDist.uniform]
  · intro x _ hx; simp [ProbDist.pointMass, hx]
  · simp

/-- **The bill doesn't grow with the pocket.** What `m` probes delete from a pattern is at most `m log q`, for a pocket of any size. -/
theorem bill_le (y : ι → G) (A : Finset ι) {m : ℕ} (hA : Fintype.card ι ≤ A.card + m) :
    holds (flat ι G) (fresh fun i => ProbDist.pointMass (y i)) Finset.univ - holds (flat ι G) (fresh fun i => ProbDist.pointMass (y i)) A ≤
      m * Real.log (Fintype.card G) := by
  rw [holds_pattern, holds_pattern, ← sub_mul, Finset.card_univ]
  have h1 : (Fintype.card ι : ℝ) ≤ A.card + m := by exact_mod_cast hA
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_natCast_nonneg _)

end Bill

end DimensionalUnification.FixedPrice

#print axioms DimensionalUnification.FixedPrice.card_le
#print axioms DimensionalUnification.FixedPrice.small_holds_nothing
#print axioms DimensionalUnification.FixedPrice.unknown_place
#print axioms DimensionalUnification.FixedPrice.price_exact
#print axioms DimensionalUnification.FixedPrice.one_more
#print axioms DimensionalUnification.FixedPrice.joining_saves
#print axioms DimensionalUnification.FixedPrice.one_pocket_best
#print axioms DimensionalUnification.FixedPrice.joining_pays_iff
#print axioms DimensionalUnification.FixedPrice.share_tendsto
#print axioms DimensionalUnification.FixedPrice.apart_each_pays
#print axioms DimensionalUnification.FixedPrice.apart_le
#print axioms DimensionalUnification.FixedPrice.bill_le
