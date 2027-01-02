import DimensionalUnification.Hangs.PrimePocket

/-!
# A pocket defended by locks

`PrimePocket` shows that `m` relations can bring back any `m` lost modes of a pocket, and that fewer never can. But locks can't hold the relations it
uses, since a lock has to move a mode that its relation takes exactly once. This file gives relations that locks can hold.

## The relations

Choose `m` of the pocket's modes, `P`, and call the rest `D`. Each `q` in `P` carries one relation: `q` itself, once, and every mode `p` of `D`
weighted by the product of `p - q'` over the other `q'` in `P`.

## Theorems

* `brings_back`: these relations settle any lost modes, as long as no more are lost than `P` has, up to a whole number of even steps round the circle.
  It doesn't matter which are lost. The modes that carry the relations can be lost like any other.
* `locks_defend`: **`m` locks, all holding at once, defend a pocket of any size against the loss of any `m` of its modes**, up to finitely many
  readings. They leave `|S| - m` dimensions free.
* `fewer_never`, `price_in_locks`: fewer than `m` locks never do, whatever they relate. **So the price is exactly `m` locks, at any size.**

## Assumed

The prime whole as in `Whole`. Which modes were lost is known. Each lock has a fresh mode of its own outside the pocket, whose reading at the start is known.

## Not shown

* How fast these relations drift. Each has to be reset, and the weights can make them fast. For one lost mode `PrimePocket.slow_and_safe` has slow ones.
* How many readings are left. It is finite, and isn't shown to be least.
* That the whole makes these locks by itself.

## Sources

Relations like these are the parity checks of a code that loses as little as it can (Reed and Solomon 1960). Writing each check with a mode of its own is the
usual systematic form.
-/

namespace DimensionalUnification.LockedPocket

open Finsupp Polynomial DimensionalUnification.Whole DimensionalUnification.Hysteresis DimensionalUnification.PrimePocket
open scoped BigOperators

noncomputable section

/-- The product of `X - q` over `A`, at the mode `p`. -/
def away (A : Finset Nat.Primes) (p : Nat.Primes) : ℤ := ∏ q ∈ A, ((p.val : ℤ) - q.val)

theorem away_ne_zero {A : Finset Nat.Primes} {p : Nat.Primes} (h : p ∉ A) : away A p ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun q hq => sub_ne_zero.2 fun e => h (by rwa [Subtype.ext (by exact_mod_cast e : p.val = q.val)])

theorem away_eq_zero {A : Finset Nat.Primes} {p : Nat.Primes} (h : p ∈ A) : away A p = 0 := Finset.prod_eq_zero h (sub_self _)

/-- The relation that `q` carries. -/
def parity (P D : Finset Nat.Primes) (q : Nat.Primes) : Relation := single q 1 + ∑ p ∈ D, single p (away (P.erase q) p)

theorem parity_apply (P D : Finset Nat.Primes) (q s : Nat.Primes) :
    parity P D q s = (if q = s then 1 else 0) + if s ∈ D then away (P.erase q) s else 0 := by
  simp [parity, Finsupp.single_apply]

theorem relPhase_parity (P D : Finset Nat.Primes) (q : Nat.Primes) (θ : State) :
    relPhase θ (parity P D q) = θ q + ∑ p ∈ D, away (P.erase q) p • θ p := by
  simp [relPhase, parity, map_add, map_sum, linearCombination_single]

/-- Interpolation in whole numbers: a product of fewer than `|A|` differences is a fixed combination of the products that leave out one of `A`. -/
theorem interpolate (A B : Finset Nat.Primes) (h : B.card < A.card) : ∃ c : Nat.Primes → ℤ, ∀ p : Nat.Primes,
    (∏ q ∈ A, away (A.erase q) q) * away B p = ∑ q ∈ A, c q * away (A.erase q) p := by
  let v : Finset Nat.Primes → ℤ[X] := fun A => ∏ q ∈ A, (X - C (q.val : ℤ))
  have hv : ∀ A (p : Nat.Primes), (v A).eval (p.val : ℤ) = away A p := fun A p => by simp [v, away, eval_prod]
  have hd : ∀ A, (v A).natDegree = A.card := fun A => natDegree_finsetProd_X_sub_C_eq_card _ _
  let c : Nat.Primes → ℤ := fun q => (∏ q' ∈ A.erase q, away (A.erase q') q') * away B q
  refine ⟨c, fun p => ?_⟩
  have key : C (∏ q ∈ A, away (A.erase q) q) * v B = ∑ q ∈ A, C (c q) * v (A.erase q) := by
    have hinj : Set.InjOn (fun q : Nat.Primes => (q.val : ℤ)) A := fun a _ b _ e => Subtype.ext (by
      have e' : (a.val : ℤ) = b.val := e
      exact_mod_cast e')
    refine eq_of_degrees_lt_of_eval_index_eq A hinj ?_ ?_ fun s hs => ?_
    · exact degree_le_natDegree.trans_lt (by exact_mod_cast (natDegree_C_mul_le _ _).trans_lt (by rwa [hd]))
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun q hq => ?_)
      exact degree_le_natDegree.trans_lt (by exact_mod_cast (natDegree_C_mul_le _ _).trans_lt (by rw [hd]; exact Finset.card_erase_lt_of_mem hq))
    · simp only [eval_mul, eval_C, eval_finsetSum, hv]
      rw [Finset.sum_eq_single s, ← Finset.mul_prod_erase _ _ hs]
      · simp only [c]; ring
      · intro q _ hqs
        rw [away_eq_zero (Finset.mem_erase.2 ⟨hqs.symm, hs⟩), mul_zero]
      · exact fun h => absurd hs h
  have := congrArg (eval (p.val : ℤ)) key
  simpa only [eval_mul, eval_C, eval_finsetSum, hv] using this

/-- **Any `|P|` lost modes come back**, up to a whole number of even steps round the circle, which doesn't depend on the state. -/
theorem brings_back {P D L : Finset Nat.Primes} (hPD : Disjoint P D) (hL : L ⊆ P ∪ D) (hc : L.card ≤ P.card) {p : Nat.Primes} (hp : p ∈ L) :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ θ φ : State, (∀ s ∈ P ∪ D, s ∉ L → θ s = φ s) → (∀ q ∈ P, relPhase θ (parity P D q) = relPhase φ (parity P D q)) →
      n • (θ p - φ p) = 0 := by
  classical
  set A := P \ L with hA
  set B := L ∩ D with hB
  have hBA : B.card ≤ A.card := by
    have h1 : (L ∩ P).card + B.card = L.card := by
      rw [← Finset.card_union_of_disjoint ((hPD.mono_left Finset.inter_subset_right).mono_right Finset.inter_subset_right),
        ← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hL]
    have h2 : A.card + (P ∩ L).card = P.card := Finset.card_sdiff_add_card_inter P L
    rw [Finset.inter_comm] at h2
    omega
  -- what each relation says about the lost modes
  have rel : ∀ θ φ : State, (∀ s ∈ P ∪ D, s ∉ L → θ s = φ s) → (∀ q ∈ P, relPhase θ (parity P D q) = relPhase φ (parity P D q)) →
      ∀ q ∈ P, (θ q - φ q) + ∑ s ∈ B, away (P.erase q) s • (θ s - φ s) = 0 := by
    intro θ φ hout h q hq
    have h1 := sub_eq_zero.2 (h q hq)
    rw [relPhase_parity, relPhase_parity, add_sub_add_comm, ← Finset.sum_sub_distrib] at h1
    simp_rw [← smul_sub] at h1
    rw [← h1]
    congr 1
    refine Finset.sum_subset Finset.inter_subset_right fun s hs hsB => ?_
    rw [hout s (Finset.mem_union_right _ hs) fun hsL => hsB (Finset.mem_inter.2 ⟨hsL, hs⟩), sub_self, smul_zero]
  -- the lost modes of `D`
  have main : ∀ s ∈ B, ∃ n : ℤ, n ≠ 0 ∧ ∀ θ φ : State, (∀ s ∈ P ∪ D, s ∉ L → θ s = φ s) →
      (∀ q ∈ P, relPhase θ (parity P D q) = relPhase φ (parity P D q)) → n • (θ s - φ s) = 0 := by
    intro s hs
    obtain ⟨c, hc'⟩ := interpolate A (B.erase s) ((Finset.card_erase_lt_of_mem hs).trans_le hBA)
    have hsP : s ∉ P := fun h => Finset.disjoint_left.1 hPD h (Finset.mem_inter.1 hs).2
    refine ⟨(∏ q ∈ A, away (A.erase q) q) * away (B.erase s) s * away (P ∩ L) s,
      mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun q _ => away_ne_zero (Finset.notMem_erase _ _)) (away_ne_zero (Finset.notMem_erase _ _)))
        (away_ne_zero fun h => hsP (Finset.mem_inter.1 h).1), fun θ φ hout h => ?_⟩
    have split : ∀ q ∈ A, ∀ t, away (P.erase q) t = away (A.erase q) t * away (P ∩ L) t := by
      intro q hq t
      have hqL := (Finset.mem_sdiff.1 hq).2
      have e : P.erase q = A.erase q ∪ (P ∩ L) := by
        ext x
        simp only [hA, Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases h3 : x ∈ L
          · exact Or.inr ⟨h2, h3⟩
          · exact Or.inl ⟨h1, h2, h3⟩
        · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2⟩
          · exact ⟨fun e => hqL (e ▸ h2), h1⟩
      rw [away, e, Finset.prod_union]
      · rfl
      · rw [Finset.disjoint_left]
        intro x hx hx'
        exact (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hx)).2 (Finset.mem_inter.1 hx').2
    have h1 : ∀ q ∈ A, ∑ t ∈ B, (away (A.erase q) t * away (P ∩ L) t) • (θ t - φ t) = 0 := by
      intro q hq
      obtain ⟨hqP, hqL⟩ := Finset.mem_sdiff.1 hq
      have := rel θ φ hout h q hqP
      rw [hout q (Finset.mem_union_left _ hqP) hqL, sub_self, zero_add] at this
      rw [← this]
      exact Finset.sum_congr rfl fun t _ => by rw [split q hq]
    have h2 : ∑ t ∈ B, ((∏ q ∈ A, away (A.erase q) q) * away (B.erase s) t * away (P ∩ L) t) • (θ t - φ t) = 0 := by
      simp_rw [hc', Finset.sum_mul, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun q hq => ?_
      simp_rw [mul_assoc, mul_smul (c q)]
      rw [← Finset.smul_sum, h1 q hq, smul_zero]
    rwa [Finset.sum_eq_single_of_mem s hs fun t ht hts => by
      rw [away_eq_zero (Finset.mem_erase.2 ⟨hts, ht⟩), mul_zero, zero_mul, zero_smul]] at h2
  rcases Finset.mem_union.1 (hL hp) with hpP | hpD
  · choose! n hn0 hn using main
    refine ⟨∏ s ∈ B, n s, Finset.prod_ne_zero_iff.2 hn0, fun θ φ hout h => ?_⟩
    have h1 := rel θ φ hout h p hpP
    rw [eq_neg_of_add_eq_zero_left h1, smul_neg, Finset.smul_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [← Finset.prod_erase_mul _ _ hs, smul_comm, mul_smul, hn s hs θ φ hout h, smul_zero, smul_zero]
  · exact main p (Finset.mem_inter.2 ⟨hp, hpD⟩)

/-- Finitely many readings, once each lost mode is known up to even steps. -/
theorem finite_of_steps {L : Finset Nat.Primes} {n : L → ℤ} (hn : ∀ p, n p ≠ 0) (θ : State) :
    {x : L → ModePhase | ∀ p, n p • (x p - θ p) = 0}.Finite := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have h1 : ∀ p : L, {x : ModePhase | n p • (x - θ p) = 0}.Finite := by
    intro p
    refine ((AddCircle.finite_torsion (2 * Real.pi) (Int.natAbs_pos.2 (hn p))).image fun u => u + θ p).subset fun x hx => ⟨x - θ p, ?_, by simp⟩
    have hx' : n p • (x - θ p) = 0 := hx
    change (n p).natAbs • (x - θ p) = 0
    rcases Int.natAbs_eq (n p) with h' | h' <;> rw [h'] at hx'
    · rwa [natCast_zsmul] at hx'
    · rwa [neg_smul, neg_eq_zero, natCast_zsmul] at hx'
  exact (Set.Finite.pi fun p => h1 p).subset fun x hx p _ => hx p

/-- **`m` locks defend a pocket of any size against the loss of any `m` modes.** They all hold at once. Start the whole in any two states with the same
readings in the locks' fresh modes. If the modes that are left agree after the locks, the lost ones have finitely many readings. -/
theorem locks_defend (S : Finset Nat.Primes) {m : ℕ} (hm : m ≤ S.card) : ∃ R : Program, Good R ∧ R.length = m ∧ dimension S R = S.card - m ∧
    (∀ M ∈ R, M.k.support ⊆ S ∧ M.q ∈ S ∧ M.r ∉ S) ∧ ∀ L ⊆ S, L.card ≤ m → ∀ θ : State,
      {x : L → ModePhase | ∃ φ : State, (∀ M ∈ R, φ M.r = θ M.r) ∧ (∀ p ∈ S, p ∉ L → run R φ p = run R θ p) ∧ ∀ p : L, run R φ p = x p}.Finite := by
  classical
  obtain ⟨P, hPS, hP⟩ := Finset.exists_subset_card_eq hm
  set D := S \ P with hD
  have hPD : Disjoint P D := Finset.disjoint_sdiff
  have hU : P ∪ D = S := Finset.union_sdiff_of_subset hPS
  obtain ⟨e, he, heS⟩ := always_room S
  let r : Nat.Primes → Nat.Primes := fun q => e q.val
  have hr : ∀ q q', r q = r q' → q = q' := fun q q' h => Subtype.ext (he h)
  have hrS : ∀ q, r q ∉ S := fun q => heS _
  have hq0 : ∀ q ∈ P, q ∉ D := fun q hq => Finset.disjoint_left.1 hPD hq
  have hr0 : ∀ q ∈ P, ∀ q', parity P D q (r q') = 0 := by
    intro q hq q'
    have h1 : q ≠ r q' := fun h => hrS q' (by rw [← h]; exact hPS hq)
    have h2 : r q' ∉ D := fun h => hrS q' (Finset.sdiff_subset h)
    simp [parity_apply, h1, h2]
  let lk : P → Lock := fun q => ⟨parity P D q, q, r q, by simp [parity_apply, hq0 q q.2], hr0 q q.2 q⟩
  have good : ∀ l : List P, l.Nodup → Good (l.map lk) := by
    intro l hl
    induction l with
    | nil => trivial
    | cons q l ih =>
      obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
      refine ⟨fun M hM => ?_, ih h2⟩
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hM
      have hne : (q' : Nat.Primes) ≠ q := fun h => h1 (Subtype.ext h ▸ hq')
      refine ⟨?_, hr0 q' q'.2 q, fun h => hrS q ?_, fun h => hne (hr _ _ h)⟩
      · change parity P D q' q = 0
        simp [parity_apply, hne, hq0 q q.2]
      · have h' : (q' : Nat.Primes) = r q := h
        rw [← h']; exact hPS q'.2
  have hR := good P.attach.toList (Finset.nodup_toList _)
  have hlen : (P.attach.toList.map lk).length = m := by simp [hP]
  refine ⟨P.attach.toList.map lk, hR, hlen, by rw [dimension_eq S hR, hlen], fun M hM => ?_, fun L hL hLm θ => ?_⟩
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hM
    refine ⟨fun s hs => ?_, hPS q.2, hrS q⟩
    have h := Finsupp.mem_support_iff.1 hs
    change parity P D q s ≠ 0 at h
    rw [parity_apply] at h
    by_cases h1 : (q : Nat.Primes) = s
    · exact h1 ▸ hPS q.2
    · by_cases h2 : s ∈ D
      · exact Finset.sdiff_subset h2
      · simp [h1, h2] at h
  · choose n hn0 hn using fun p : L => brings_back hPD (hU.symm ▸ hL) (hP.symm ▸ hLm) p.2
    refine (finite_of_steps hn0 (run (P.attach.toList.map lk) θ)).subset ?_
    rintro x ⟨φ, h1, h2, h3⟩ p
    rw [← h3 p]
    refine hn p _ _ (fun s hs hsL => h2 s (hU ▸ hs) hsL) fun q hq => ?_
    have hmem : lk ⟨q, hq⟩ ∈ P.attach.toList.map lk := List.mem_map.2 ⟨⟨q, hq⟩, by simp, rfl⟩
    exact (all_held hR φ _ hmem).trans ((h1 _ hmem).trans (all_held hR θ _ hmem).symm)

theorem run_surjective (R : Program) : Function.Surjective (run R) := by
  induction R with
  | nil => exact Function.surjective_id
  | cons M R ih =>
    intro θ
    obtain ⟨φ, h⟩ := ih (M.act θ)
    exact ⟨φ, by rw [run, h, M.act_act]⟩

/-- What the lost modes `L` of the pocket `S` could be, once the locks `R` have acted: every start with the same readings in the fresh modes that leaves the
rest of the pocket as it is. -/
def left (R : Program) (S L : Finset Nat.Primes) (θ : State) : Set (L → ModePhase) :=
  {x | ∃ φ : State, (∀ M ∈ R, φ M.r = θ M.r) ∧ (∀ p ∈ S, p ∉ L → run R φ p = run R θ p) ∧ ∀ p : L, run R φ p = x p}

/-- **Fewer locks never do**, whatever they relate. -/
theorem fewer_never {R : Program} (hR : Good R) (S : Finset Nat.Primes) {L : Finset Nat.Primes} (h : R.length < L.card) (θ : State) :
    (left R S L θ).Infinite := by
  refine (too_few (fun i : Fin R.length => (R.get i).k) S h (run R θ)).mono ?_
  rintro x ⟨ψ, h1, h2, h3⟩
  obtain ⟨φ, rfl⟩ := run_surjective R ψ
  refine ⟨φ, fun M hM => ?_, h1, h3⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hM
  exact (all_held hR φ _ hM).symm.trans ((h2 i).trans (all_held hR θ _ hM))

/-- **The price of defence, in locks.** A pocket of any size can be defended by `n` locks against the loss of any `m` of its modes exactly when `n` is at
least `m`. -/
theorem price_in_locks (S : Finset Nat.Primes) {m n : ℕ} (hm : m ≤ S.card) (hn : n ≤ S.card) :
    (∃ R : Program, Good R ∧ R.length = n ∧ ∀ L ⊆ S, L.card ≤ m → ∀ θ, (left R S L θ).Finite) ↔ m ≤ n := by
  constructor
  · rintro ⟨R, hR, rfl, h⟩
    by_contra hlt
    obtain ⟨L, hL, hc⟩ := Finset.exists_subset_card_eq hm
    exact fewer_never hR S (by omega) 0 (h L hL hc.le 0)
  · intro h
    obtain ⟨R, h1, h2, -, -, h3⟩ := locks_defend S hn
    exact ⟨R, h1, h2, fun L hL hc θ => h3 L hL (hc.trans h) θ⟩

end

end DimensionalUnification.LockedPocket

#print axioms DimensionalUnification.LockedPocket.interpolate
#print axioms DimensionalUnification.LockedPocket.brings_back
#print axioms DimensionalUnification.LockedPocket.locks_defend
#print axioms DimensionalUnification.LockedPocket.fewer_never
#print axioms DimensionalUnification.LockedPocket.price_in_locks
