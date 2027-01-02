import DimensionalUnification.Hangs.Upkeep

/-!
# The contest for modes is a convex game

The players are the modes of one whole, and a pocket is a set of them. What a pocket holds is `Upkeep.holds`: how far its modes together stand from
the thermal state, in nats. There is no clock. A contest here is a fact about the shape of one state.

## Theorems

* `convex`, `between_nonneg`: pockets hold at least as much together as apart. So this is a convex game, in Shapley's sense.
* `stable_share`: what a pocket holds can be shared out so that no group of its modes would hold more by leaving. A pocket can hold together.
* `bid_eq`: the most a pocket can gain from one more mode is what the mode holds alone plus what joins it to the pocket.
* `grown_bids_more`: as a pocket grows, its bid for any other mode never falls.
* `size_alone`, `bid_lt_iff`: **size alone wins nothing.** Of two rivals, the one that the mode is more joined to bids more.
* `joint_bid`: a relation among `n` modes can be invisible to every smaller pocket. The one with all the other modes bids `log q` for the last,
  and a pocket that lacks even one more bids nothing. No account of the modes two at a time, or `n - 1` at a time, sees it.
* `value`: **the probing game.** A rival takes any `m` of `n` modes. By spreading its probes it can always take the share `m / n` of what is held,
  however the modes are joined. An even spread never loses more. So the share left is `1 - m / n`, and a fixed number of probes matters less and
  less as the modes grow in number.

## Assumed

A finite cut of the whole, and a thermal state with every value possible. In `value` the rival knows which modes it took.

## Readings

* The modes are parts of one whole, and "pocket", "bid" and "rival" are names for facts about its state. Nothing chooses anything.
* `value` is about how much is held. Whether the *pattern* survives is another question, and there joining is what helps: see `FixedPrice`.

## Not shown

That a mode goes to the pocket that bids most. `Settling` shows what follows if it does.

## Sources

Convex games and the share-out are Shapley's (1971). `convex` is strong subadditivity of entropy (Lieb and Ruskai 1973, for the quantum case).
-/

namespace DimensionalUnification.ModeGame

open DimensionalUnification.S0 DimensionalUnification.S1 DimensionalUnification.S3 DimensionalUnification.SecondLaw
open DimensionalUnification.Upkeep
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ι → Type*} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
variable (g : ∀ i, ProbDist (σ i))

/-! ## 1. Bids -/

theorem holds_sub (hg : ∀ i x, 0 < (g i).prob x) (p : ProbDist (∀ i, σ i)) {A C : Finset ι} (h : A ⊆ C) :
    holds g p C - holds g p A = relEntropy (keep g C p) (keep g A p) := by
  have h1 := split g hg A (keep g C p)
  rw [keep_keep, Finset.inter_eq_left.2 h] at h1
  unfold holds
  linarith

theorem support_sub (hg : ∀ i x, 0 < (g i).prob x) (p : ProbDist (∀ i, σ i)) {A C : Finset ι} (h : A ⊆ C) (s : ∀ i, σ i)
    (hs : (keep g A p).prob s = 0) : (keep g C p).prob s = 0 := by
  refine eq_zero_of_keep g hg A _ s ?_
  rwa [keep_keep, Finset.inter_eq_left.2 h]

/-- **A convex game.** Two pockets hold no more apart than their union and their overlap do. -/
theorem convex (hg : ∀ i x, 0 < (g i).prob x) (p : ProbDist (∀ i, σ i)) (A C : Finset ι) :
    holds g p A + holds g p C ≤ holds g p (A ∪ C) + holds g p (A ∩ C) := by
  have h1 := holds_sub g hg p (Finset.inter_subset_left : A ∩ C ⊆ A)
  have h2 := holds_sub g hg p (Finset.subset_union_right : C ⊆ A ∪ C)
  have h3 := keep_contracts g A (keep g (A ∪ C) p) (keep g C p) (support_sub g hg p Finset.subset_union_right)
  rw [keep_keep, keep_keep, Finset.inter_eq_left.2 Finset.subset_union_left] at h3
  linarith

/-- What joining two pockets adds: what they hold between them and neither holds alone. -/
def between (p : ProbDist (∀ i, σ i)) (A C : Finset ι) : ℝ := holds g p (A ∪ C) - holds g p A - holds g p C

/-- Joining never loses. -/
theorem between_nonneg (hg : ∀ i x, 0 < (g i).prob x) (p : ProbDist (∀ i, σ i)) {A C : Finset ι} (h : Disjoint A C) :
    0 ≤ between g p A C := by
  have := convex g hg p A C
  rw [Finset.disjoint_iff_inter_eq_empty.1 h, holds_empty] at this
  unfold between
  linarith

/-- The most a pocket can gain from one more mode. -/
def bid (p : ProbDist (∀ i, σ i)) (A : Finset ι) (i : ι) : ℝ := holds g p (insert i A) - holds g p A

/-- **A bid is what the mode holds alone, and what joins it to the pocket.** -/
theorem bid_eq (p : ProbDist (∀ i, σ i)) (A : Finset ι) (i : ι) : bid g p A i = holds g p {i} + between g p {i} A := by
  rw [bid, between, Finset.insert_eq]
  ring

/-- **A pocket that grows never bids less.** -/
theorem grown_bids_more (hg : ∀ i x, 0 < (g i).prob x) (p : ProbDist (∀ i, σ i)) {A C : Finset ι} (h : A ⊆ C) {i : ι} (hi : i ∉ C) :
    bid g p A i ≤ bid g p C i := holds_convex g hg p h hi

/-- Of two rivals the one that the mode is more joined to bids more. Nothing else about them enters. -/
theorem bid_lt_iff (p : ProbDist (∀ i, σ i)) (A C : Finset ι) (i : ι) :
    bid g p A i < bid g p C i ↔ between g p {i} A < between g p {i} C := by
  rw [bid_eq, bid_eq]
  exact add_lt_add_iff_left _

/-- **A pocket can hold together.** What it holds can be shared out among its modes so that no group would hold more by leaving. -/
theorem stable_share (hg : ∀ i x, 0 < (g i).prob x) (p : ProbDist (∀ i, σ i)) (T : Finset ι) :
    ∃ x : ι → ℝ, ∑ i ∈ T, x i = holds g p T ∧ ∀ A ⊆ T, holds g p A ≤ ∑ i ∈ A, x i := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp [holds_empty], fun A hA => by simp [Finset.subset_empty.1 hA, holds_empty]⟩
  | insert j T hj ih =>
    obtain ⟨x, hx, hA⟩ := ih
    refine ⟨Function.update x j (bid g p T j), ?_, fun A hAT => ?_⟩
    · rw [Finset.sum_insert hj, Function.update_self, Finset.sum_update_of_notMem hj, hx, bid]; ring
    · by_cases hjA : j ∈ A
      · have h1 : A.erase j ⊆ T := by
          rw [← Finset.erase_insert hj]; exact Finset.erase_subset_erase j hAT
        have h2 := grown_bids_more g hg p h1 hj
        rw [bid, Finset.insert_erase hjA] at h2
        rw [← Finset.add_sum_erase _ _ hjA, Function.update_self, Finset.sum_update_of_notMem (Finset.notMem_erase j A)]
        linarith [hA _ h1]
      · rw [Finset.sum_update_of_notMem hjA]
        exact hA A fun i hi => (Finset.mem_insert.1 (hAT hi)).resolve_left fun h => hjA (h ▸ hi)

/-! ## 2. Modes that nothing joins -/

omit [∀ i, DecidableEq (σ i)] in
theorem relEntropy_fresh (a b : ∀ i, ProbDist (σ i)) (hb : ∀ i x, 0 < (b i).prob x) :
    relEntropy (fresh a) (fresh b) = ∑ i, relEntropy (a i) (b i) := by
  have h1 : ∀ s : ∀ i, σ i, (fresh a).prob s * Real.log ((fresh a).prob s / (fresh b).prob s) =
      ∑ i, ∏ j, (a j).prob (s j) * (if j = i then Real.log ((a j).prob (s j) / (b j).prob (s j)) else 1) := by
    intro s
    simp_rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ, Finset.mem_univ, ite_true, ← Finset.mul_sum]
    change (∏ i, (a i).prob (s i)) * Real.log ((∏ i, (a i).prob (s i)) / ∏ i, (b i).prob (s i)) = _
    rcases eq_or_ne (∏ i, (a i).prob (s i)) 0 with h | h
    · simp [h]
    · rw [← Finset.prod_div_distrib, Real.log_prod]
      intro i _
      exact div_ne_zero (Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)) (hb i _).ne'
  unfold relEntropy
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_prod (fun j x => (a j).prob x * if j = i then Real.log ((a j).prob x / (b j).prob x) else 1), Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, (a j).sum_eq_one]
  · simp

theorem keep_fresh (a : ∀ i, ProbDist (σ i)) (A : Finset ι) :
    keep g A (fresh a) = fresh fun i => if i ∈ A then a i else g i := by
  ext s
  simp only [keep, fresh, kern, ← Finset.prod_mul_distrib]
  rw [sum_prod (fun i x => (a i).prob x * if i ∈ A then (if x = s i then 1 else 0) else (g i).prob (s i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ A <;> simp [h, ← Finset.sum_mul, (a i).sum_eq_one]

/-- Modes that nothing joins hold what each one holds. -/
theorem holds_fresh (hg : ∀ i x, 0 < (g i).prob x) (a : ∀ i, ProbDist (σ i)) (A : Finset ι) :
    holds g (fresh a) A = ∑ i ∈ A, relEntropy (a i) (g i) := by
  rw [holds, keep_fresh, relEntropy_fresh _ _ hg, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
  rw [Finset.sum_congr rfl (g := fun i => relEntropy (a i) (g i)) fun i hi => by simp [(Finset.mem_filter.1 hi).2],
    Finset.sum_eq_zero (s := Finset.univ.filter (¬ · ∈ A)) fun i hi => by simp [(Finset.mem_filter.1 hi).2, relEntropy_self]]
  simp

/-- **Size alone wins nothing.** Where nothing joins the modes, every pocket bids the same for a mode, however large it is. -/
theorem size_alone (hg : ∀ i x, 0 < (g i).prob x) (a : ∀ i, ProbDist (σ i)) {A : Finset ι} {i : ι} (hi : i ∉ A) :
    bid g (fresh a) A i = relEntropy (a i) (g i) := by
  rw [bid, holds_fresh g hg, holds_fresh g hg, Finset.sum_insert hi]
  ring

/-! ## 3. Probing -/

variable {K : Type*} [Fintype K]

/-- What is left on average when a rival takes the modes outside `kept k`, with chance `w k`, and knows which it took. -/
def left (w : ProbDist K) (kept : K → Finset ι) (p : ProbDist (∀ i, σ i)) : ℝ := ∑ k, w.prob k * holds g p (kept k)

/-- **No geometry hides from a rival that spreads its probes.** If it takes each mode equally often, it takes that share of what is held,
however the modes are joined. -/
theorem left_le (hg : ∀ i x, 0 < (g i).prob x) (w : ProbDist K) (kept : K → Finset ι) {c : ℝ}
    (hc : ∀ i, ∑ k, (if i ∈ kept k then w.prob k else 0) ≤ c) (p : ProbDist (∀ i, σ i)) :
    left g w kept p ≤ c * holds g p Finset.univ := by
  have h := average_kept g hg p w kept (H := ∅) (fun k => Finset.empty_subset _) (fun i _ => hc i) Finset.univ
  simpa [holds_empty, left] using h

/-- **No rival does better against an even spread.** If the modes hold `v` each and nothing joins them, a rival that takes at most `m` of them
leaves the rest, however it chooses. -/
theorem le_left (hg : ∀ i x, 0 < (g i).prob x) (w : ProbDist K) (kept : K → Finset ι) {m : ℕ}
    (hm : ∀ k, Fintype.card ι ≤ (kept k).card + m) (a : ∀ i, ProbDist (σ i)) {v : ℝ} (hv0 : 0 ≤ v) (hv : ∀ i, relEntropy (a i) (g i) = v) :
    ((Fintype.card ι : ℝ) - m) * v ≤ left g w kept (fresh a) := by
  have h1 : ∀ k, ((Fintype.card ι : ℝ) - m) * v ≤ holds g (fresh a) (kept k) := by
    intro k
    rw [holds_fresh g hg, Finset.sum_congr rfl fun i _ => hv i, Finset.sum_const, nsmul_eq_mul]
    have : (Fintype.card ι : ℝ) ≤ (kept k).card + m := by exact_mod_cast hm k
    exact mul_le_mul_of_nonneg_right (by linarith) hv0
  calc ((Fintype.card ι : ℝ) - m) * v = ∑ k, w.prob k * (((Fintype.card ι : ℝ) - m) * v) := by rw [← Finset.sum_mul, w.sum_eq_one, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h1 k) (w.nonneg k)

end

/-! ### The even prober, and the value of the game -/

noncomputable section

variable {n : ℕ} [NeZero n] {σ : ZMod n → Type*} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)] (g : ∀ i, ProbDist (σ i))

/-- Take `m` modes in a row, and leave the others. -/
def row (m : ℕ) (k : ZMod n) : Finset (ZMod n) := Finset.univ.filter fun i => m ≤ (i - k).val

theorem card_row {m : ℕ} (hm : m ≤ n) (k : ZMod n) : (row m k).card + m = n := by
  have h1 : (row m k).card = (Finset.univ.filter fun i : ZMod n => m ≤ i.val).card := by
    refine Finset.card_bij (fun i _ => i - k) (fun i hi => by simpa [row] using hi) (fun _ _ _ _ h => by simpa using h)
      fun i hi => ⟨i + k, by simpa [row] using hi, by simp⟩
  have h2 : (Finset.univ.filter fun i : ZMod n => m ≤ i.val).card = (Finset.Ico m n).card :=
    Finset.card_bij (fun i _ => i.val) (fun i hi => by simpa [ZMod.val_lt] using hi) (fun _ _ _ _ h => ZMod.val_injective n h)
      fun i hi => ⟨(i : ZMod n), by simpa [ZMod.val_cast_of_lt (Finset.mem_Ico.1 hi).2] using (Finset.mem_Ico.1 hi).1,
        ZMod.val_cast_of_lt (Finset.mem_Ico.1 hi).2⟩
  rw [h1, h2, Nat.card_Ico]
  omega

theorem row_even {m : ℕ} (hm : m ≤ n) (i : ZMod n) :
    ∑ k, (if i ∈ row m k then (ProbDist.uniform : ProbDist (ZMod n)).prob k else 0) = 1 - (m : ℝ) / n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h1 : (Finset.univ.filter fun k => i ∈ row m k).card = (row m (0 : ZMod n)).card :=
    Finset.card_bij (fun k _ => i - k) (fun k hk => by simpa [row] using hk) (fun _ _ _ _ h => by simpa using h)
      fun j hj => ⟨i - j, by simpa [row] using hj, by simp⟩
  have h2 : ((row m (0 : ZMod n)).card : ℝ) + m = n := by exact_mod_cast card_row hm (0 : ZMod n)
  rw [← Finset.sum_filter, Finset.sum_congr rfl fun k _ => show (ProbDist.uniform : ProbDist (ZMod n)).prob k = 1 / n by simp [ProbDist.uniform],
    Finset.sum_const, h1, nsmul_eq_mul]
  field_simp
  linarith

/-- **The value of the probing game is `1 - m / n`.** A rival that takes `m` of `n` modes can always take the share `m / n`, and an even spread
never loses more. So a fixed number of probes takes a share that goes to nothing as the modes grow in number. -/
theorem value (hg : ∀ i x, 0 < (g i).prob x) {m : ℕ} (hm : m ≤ n) :
    (∀ p, left g (ProbDist.uniform : ProbDist (ZMod n)) (row m) p ≤ (1 - (m : ℝ) / n) * holds g p Finset.univ) ∧
      ∀ (a : ∀ i, ProbDist (σ i)) (v : ℝ), 0 ≤ v → (∀ i, relEntropy (a i) (g i) = v) →
        ∀ (K : Type) [Fintype K] (w : ProbDist K) (kept : K → Finset (ZMod n)), (∀ k, n ≤ (kept k).card + m) →
          (1 - (m : ℝ) / n) * holds g (fresh a) Finset.univ ≤ left g w kept (fresh a) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  refine ⟨fun p => left_le g hg _ _ (fun i => (row_even hm i).le) p, fun a v hv0 hv K _ w kept hk => ?_⟩
  have h := le_left g hg w kept (m := m) (by simpa using hk) a hv0 hv
  refine le_of_eq_of_le ?_ h
  rw [holds_fresh g hg, Finset.sum_congr rfl fun i _ => hv i]
  simp
  field_simp

end

/-! ## 4. A relation that only the whole pocket sees -/

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- Every mode evenly spread over its values. -/
def flat (ι : Type*) (G : Type*) [Fintype G] [AddCommGroup G] : ι → ProbDist G := fun _ => ProbDist.uniform

omit [Fintype ι] [DecidableEq ι] [DecidableEq G] in
theorem flat_pos (i : ι) (x : G) : 0 < (flat ι G i).prob x := by simp [flat, ProbDist.uniform, Fintype.card_pos]

omit [DecidableEq G] in
theorem sum_level [Nonempty ι] (f : G → ℝ) :
    (Fintype.card G : ℝ) * ∑ s : ι → G, f (∑ i, s i) = (Fintype.card G : ℝ) ^ Fintype.card ι * ∑ x, f x := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have h1 : ∀ c : G, ∑ s : ι → G, f (∑ i, s i) = ∑ s : ι → G, f (∑ i, s i + c) := by
    intro c
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single j c : ι → G))]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Finset.sum_add_distrib]
  calc (Fintype.card G : ℝ) * ∑ s : ι → G, f (∑ i, s i) = ∑ c : G, ∑ s : ι → G, f (∑ i, s i + c) := by
        rw [← Finset.sum_congr rfl fun c _ => h1 c]; simp
    _ = ∑ s : ι → G, ∑ x, f x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Equiv.sum_comp (Equiv.addLeft (∑ i, s i)) f
    _ = _ := by simp

/-- One relation among all the modes, and nothing else: they sum to zero. -/
def joint (ι G : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype G] [DecidableEq G] [AddCommGroup G] : ProbDist (ι → G) where
  prob s := (Fintype.card G : ℝ) / (Fintype.card G : ℝ) ^ Fintype.card ι * if ∑ i, s i = 0 then 1 else 0
  nonneg s := by positivity
  sum_eq_one := by
    have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h := sum_level (ι := ι) (G := G) fun x => if x = 0 then 1 else 0
    rw [← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one] at h
    rw [div_mul_eq_mul_div, h, div_self (pow_ne_zero _ hG)]

variable [Nonempty ι]

theorem joint_unseen (A : Finset ι) (hA : A ≠ Finset.univ) : keep (flat ι G) A (joint ι G) = fresh (flat ι G) := by
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨j, hj⟩ : ∃ j, j ∉ A := by
    by_contra h; push Not at h; exact hA (Finset.eq_univ_iff_forall.2 h)
  have h1 : keep (flat ι G) (Finset.univ.erase j) (joint ι G) = fresh (flat ι G) := by
    ext s
    set t : ι → G := Function.update s j (s j - ∑ i, s i) with ht
    have hsum : ∑ i, t i = 0 := by
      rw [ht, Finset.sum_update_of_mem (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
      abel
    have hone : ∀ u : ι → G, u ≠ t → (joint ι G).prob u * kern (flat ι G) (Finset.univ.erase j) u s = 0 := by
      intro u hu
      by_cases h0 : ∑ i, u i = 0
      · by_cases h2 : ∀ i, i ≠ j → u i = s i
        · refine absurd (funext fun i => ?_) hu
          by_cases hi : i = j
          · subst hi
            have h3 : ∑ k ∈ Finset.univ.erase i, u k = ∑ k ∈ Finset.univ.erase i, s k :=
              Finset.sum_congr rfl fun k hk => h2 k (Finset.ne_of_mem_erase hk)
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h3] at h0
            rw [ht, Function.update_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            rw [eq_neg_of_add_eq_zero_left h0]; abel
          · rw [ht, Function.update_of_ne hi, h2 i hi]
        · push Not at h2
          obtain ⟨i, hi, hne⟩ := h2
          rw [kern, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hne]), mul_zero]
      · simp [joint, h0]
    change ∑ u, (joint ι G).prob u * kern (flat ι G) (Finset.univ.erase j) u s = ∏ i, _
    rw [Finset.sum_eq_single t (fun u _ hu => hone u hu) (by simp)]
    have hk : kern (flat ι G) (Finset.univ.erase j) t s = 1 / (Fintype.card G : ℝ) := by
      rw [kern, Finset.prod_eq_single j]
      · simp [flat, ProbDist.uniform]
      · intro i _ hi
        simp [hi, ht]
      · simp
    rw [hk]
    simp [joint, hsum, flat, ProbDist.uniform]
    field_simp
  have h2 : keep (flat ι G) A (fresh (flat ι G)) = fresh (flat ι G) := by rw [keep_fresh]; simp
  have h3 : A ⊆ Finset.univ.erase j := fun i hi => Finset.mem_erase.2 ⟨fun h => hj (h ▸ hi), Finset.mem_univ i⟩
  rw [← h2, ← h1, keep_keep, Finset.inter_eq_left.2 h3]

/-- **Every smaller pocket sees nothing.** -/
theorem joint_part {A : Finset ι} (hA : A ≠ Finset.univ) : holds (flat ι G) (joint ι G) A = 0 := by
  rw [holds, joint_unseen A hA, relEntropy_self]

/-- **The whole pocket holds the relation.** -/
theorem joint_whole : holds (flat ι G) (joint ι G) Finset.univ = Real.log (Fintype.card G) := by
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [holds, keep_univ]
  have h : ∀ s, (joint ι G).prob s * Real.log ((joint ι G).prob s / (fresh (flat ι G)).prob s) =
      (joint ι G).prob s * Real.log (Fintype.card G) := by
    intro s
    by_cases h0 : ∑ i, s i = 0
    · congr 2
      simp [joint, h0, fresh, flat, ProbDist.uniform]
    · simp [joint, h0]
  unfold relEntropy
  simp_rw [h, ← Finset.sum_mul, (joint ι G).sum_eq_one, one_mul]

/-- **Only the pocket with all the others bids.** For the last mode it bids the whole relation. A pocket that lacks even one more bids nothing. -/
theorem joint_bid (A : Finset ι) {i : ι} (hi : i ∉ A) :
    bid (flat ι G) (joint ι G) A i = if insert i A = Finset.univ then Real.log (Fintype.card G) else 0 := by
  have hA : A ≠ Finset.univ := fun h => hi (h ▸ Finset.mem_univ i)
  rw [bid, joint_part hA, sub_zero]
  split_ifs with h
  · rw [h, joint_whole]
  · exact joint_part h

end

end DimensionalUnification.ModeGame

#print axioms DimensionalUnification.ModeGame.convex
#print axioms DimensionalUnification.ModeGame.between_nonneg
#print axioms DimensionalUnification.ModeGame.bid_eq
#print axioms DimensionalUnification.ModeGame.grown_bids_more
#print axioms DimensionalUnification.ModeGame.bid_lt_iff
#print axioms DimensionalUnification.ModeGame.stable_share
#print axioms DimensionalUnification.ModeGame.holds_fresh
#print axioms DimensionalUnification.ModeGame.size_alone
#print axioms DimensionalUnification.ModeGame.value
#print axioms DimensionalUnification.ModeGame.joint_part
#print axioms DimensionalUnification.ModeGame.joint_whole
#print axioms DimensionalUnification.ModeGame.joint_bid
