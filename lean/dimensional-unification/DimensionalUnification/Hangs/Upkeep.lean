import DimensionalUnification.Hangs.SecondLaw

/-!
# What it costs to keep a record going

One whole, `S × B`. The record is the part `S`, and `B` is the rest of the whole that it meets in one turn. A turn is a **drive** (any
reversible change of the part alone) and then an **exchange** (a reversible change of the whole that keeps its energy). Nothing is lost
from the whole. What the part loses is still there, as its correlation with the rest and as the displacement of the rest.

What a part **holds** is how far its state stands from the thermal one: `held = D(state ‖ thermal)`, in nats. A thermal part holds nothing,
and correlation between modes counts.

## Theorems

* `held_advect`: a reversible change that keeps every energy deletes nothing.
* `exchange`: what the part loses = its correlation with the bath + the bath's displacement. Exact.
* `steady`: if the turn ends where it began, then **work in = `k_B T` × what is deleted = heat out**. Exact, for any bath.
* `fade`: swap modes for fresh ones, a random set at a time. What is held falls at least by the factor `c` of the mode that is kept longest,
  however the modes are joined to each other, and however the swaps are. The reason is `holds_convex`: modes hold more together than apart.
* `unread_is_free`: **relations held unread cost nothing.** Modes the bath never meets keep all they hold. The work lies between `k_B T (1 - c)`
  and `k_B T` times what the exposed modes add, so the unread ones aren't in the bill, however many there are. What joins an unread mode to an
  exposed one is in it.
* `swapBath_keeps`, `swapBath_final`, `swapBath_fades`: a bath whose own modes change places with the part's does exactly that, by one
  reversible change that keeps the energy. So the fade is derived here and not put in.
* `run`, `ceiling`: with work `P` a turn and every mode exposed, at most `P / (k_B T (1 - c))` can be held turn after turn. No price for a bit is assumed. The price
  comes out of `exchange`.
* `keeps_going`: an example that meets all the conditions. It comes back to the same state every turn, holds something, and takes work.
  (By hand: put any state of any unread modes beside it, and it is an example for `unread_is_free`.)

## Assumed

* The bath is thermal and not yet correlated with the part at the start of each turn. So each turn meets a fresh piece of the whole.
* The exchange keeps energy, and the drive touches the part only.
* Finite types: a finite cut of the whole.

## Readings

* The drive includes the advection, and the exchange is the viscosity. For one gas an exchange does give it: in `Unification.ExchangeDiffusion` (in
  `lean/mathlib`) collisions swap the sideways velocities of two particles, and the flow that is left obeys the viscous equation in the limit. There the modes change
  places with each other, so momentum is kept. In `swapBath` they change places with fresh ones at rest, which is drag. Joining the two isn't done.
* A mode is *read* when the bath meets it. `c` is the chance that the exposed mode met least often gets through a turn.
* A unit is one turn. Nothing here sets how long a turn is.

## Not shown

That the ceiling can be reached, and the same for amplitudes that vary continuously.

## Sources

The balance behind `exchange` is `SecondLaw.heat_balance` (Esposito, Lindenberg and Van den Broeck 2010; Reeb and Wolf 2014). `exchange` itself
was proved on 24 December 2026 in nine-fourths (`exchange_step_thermal_bath`, unmerged). `holds_convex` is strong subadditivity of entropy, and
`average_kept` is an inequality of Shearer's kind. Two drafts of 1 January, `SteadyBalance` and `Exchange`, say that the equality of the three and
the exchange step fail as first stated. They count something else as deleted: the correlation alone, and the part's entropy.
-/

namespace DimensionalUnification.Upkeep

open DimensionalUnification.S0 DimensionalUnification.S1 DimensionalUnification.S3 DimensionalUnification.SecondLaw
open scoped BigOperators

noncomputable section

/-! ## 1. What a part holds, and what an exchange deletes -/

section Exchange

variable {S B : Type*} [Fintype S] [Fintype B] [Nonempty S] [Nonempty B] {bath : ThermalBath}

/-- What a part holds, in nats: how far its state stands from the thermal one. -/
def held (bath : ThermalBath) (E : S → ℝ) (p : ProbDist S) : ℝ := relEntropy p (gibbsDist E (1 / bath.kT))

theorem held_nonneg (E : S → ℝ) (p : ProbDist S) : 0 ≤ held bath E p :=
  gibbs_ineq_nonneg _ _ (gibbsDist_pos _ _)

theorem held_eq (E : S → ℝ) (p : ProbDist S) :
    bath.kT * held bath E p =
      meanEnergy E p - bath.kT * shannonEntropy p + bath.kT * Real.log (partition E (1 / bath.kT)) := by
  have h := bath.hkT.ne'
  rw [held, ReversibleExchange.relEntropy_gibbs]
  field_simp
  ring

/-- **Work is what a drive adds.** Any reversible change of the part alone costs `k_B T` times the rise in what it holds. -/
theorem work_eq (E : S → ℝ) (d : S ≃ S) (p : ProbDist S) :
    meanEnergy E (p.mapEquiv d) - meanEnergy E p = bath.kT * (held bath E (p.mapEquiv d) - held bath E p) := by
  rw [mul_sub, held_eq, held_eq, reversible_bijection_zero_entropy_change]
  ring

/-- **The reversible part deletes nothing.** A change that keeps every energy keeps what is held. -/
theorem held_advect (E : S → ℝ) (d : S ≃ S) (hd : ∀ s, E (d s) = E s) (p : ProbDist S) :
    held bath E (p.mapEquiv d) = held bath E p := by
  have h : meanEnergy E (p.mapEquiv d) = meanEnergy E p := by
    unfold meanEnergy ProbDist.mapEquiv
    rw [← Equiv.sum_comp d]
    simp [hd]
  have hw := work_eq (bath := bath) E d p
  rw [h, sub_self] at hw
  rcases mul_eq_zero.mp hw.symm with h' | h'
  · exact absurd h' bath.hkT.ne'
  · linarith

omit [Nonempty S] [Nonempty B] in
theorem meanEnergy_parts (E : S → ℝ) (e : B → ℝ) (J : ProbDist (S × B)) :
    ∑ x, J.prob x * (E x.1 + e x.2) = meanEnergy E (fstMarginal J) + meanEnergy e (sndMarginal J) := by
  simp only [mul_add, Finset.sum_add_distrib, meanEnergy, fstMarginal, sndMarginal, Finset.sum_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right (f := fun x : S × B => J.prob x * e x.2)]

variable (X : ReversibleExchange S B bath)

/-- The exchange keeps the energy of the whole. -/
def KeepsEnergy (E : S → ℝ) : Prop := ∀ x, E (X.step x).1 + X.energy (X.step x).2 = E x.1 + X.energy x.2

omit [Nonempty S] in
/-- The heat is the energy the part gives up. -/
theorem heat_eq {E : S → ℝ} (h : KeepsEnergy X E) : X.heat = meanEnergy E X.initial - meanEnergy E X.final := by
  have h1 := meanEnergy_parts E X.energy X.joint
  have h2 := meanEnergy_parts E X.energy (prodDist X.initial X.bathBefore)
  have h3 : ∑ x, X.joint.prob x * (E x.1 + X.energy x.2) =
      ∑ x, (prodDist X.initial X.bathBefore).prob x * (E x.1 + X.energy x.2) := by
    rw [← Equiv.sum_comp X.step]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [h x]
    simp [ReversibleExchange.joint, ProbDist.mapEquiv]
  rw [fstMarginal_prodDist, sndMarginal_prodDist] at h2
  unfold ReversibleExchange.heat ReversibleExchange.bathAfter ReversibleExchange.final
  linarith

/-- **The exchange step.** What the part loses is its correlation with the bath and the bath's displacement. -/
theorem exchange {E : S → ℝ} (h : KeepsEnergy X E) :
    held bath E X.initial - held bath E X.final = relEntropy X.bathAfter X.bathBefore + mutualInfo X.joint := by
  have h1 := X.heat_balance
  rw [heat_eq X h] at h1
  have h2 := held_eq (bath := bath) E X.initial
  have h3 := held_eq (bath := bath) E X.final
  refine mul_left_cancel₀ bath.hkT.ne' ?_
  unfold ReversibleExchange.residue at h1
  linarith

/-- **The steady balance.** If the exchange brings back the state the drive started from, then the work put in, `k_B T` times what the
exchange deletes, and the heat given out are the same number. -/
theorem steady {E : S → ℝ} (h : KeepsEnergy X E) (d : S ≃ S) (hd : X.initial = X.final.mapEquiv d) :
    meanEnergy E X.initial - meanEnergy E X.final = bath.kT * (held bath E X.initial - held bath E X.final) ∧
      bath.kT * (held bath E X.initial - held bath E X.final) = X.heat := by
  have := work_eq (bath := bath) E d X.final
  rw [← hd] at this
  exact ⟨this, by rw [heat_eq X h, this]⟩

end Exchange

/-! ## 2. Relative entropy under mixing -/

section LogSum

theorem log_sum {α : Type*} (s : Finset α) (a b : α → ℝ) (ha : ∀ x ∈ s, 0 ≤ a x) (hb : ∀ x ∈ s, 0 ≤ b x)
    (hab : ∀ x ∈ s, b x = 0 → a x = 0) :
    (∑ x ∈ s, a x) * Real.log ((∑ x ∈ s, a x) / ∑ x ∈ s, b x) ≤ ∑ x ∈ s, a x * Real.log (a x / b x) := by
  rcases (Finset.sum_nonneg ha).eq_or_lt with h0 | hA
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg ha).1 h0.symm
    rw [← h0, zero_mul, Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_mul]]
  have hB : 0 < ∑ x ∈ s, b x := by
    refine (Finset.sum_nonneg hb).lt_of_ne fun h => hA.ne' ?_
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hb).1 h.symm
    exact Finset.sum_eq_zero fun x hx => hab x hx (hz x hx)
  set r := (∑ x ∈ s, a x) / ∑ x ∈ s, b x with hr
  have hr0 : 0 < r := div_pos hA hB
  have key : ∀ x ∈ s, a x * Real.log r + a x - b x * r ≤ a x * Real.log (a x / b x) := by
    intro x hx
    rcases (ha x hx).eq_or_lt with h | h
    · rw [← h]; simpa using mul_nonneg (hb x hx) hr0.le
    · have hbx : 0 < b x := (hb x hx).lt_of_ne fun h' => h.ne' (hab x hx h'.symm)
      have hl := Real.log_le_sub_one_of_pos (div_pos (mul_pos hbx hr0) h)
      rw [Real.log_div (mul_pos hbx hr0).ne' h.ne', Real.log_mul hbx.ne' hr0.ne'] at hl
      have hm := mul_le_mul_of_nonneg_left hl h.le
      have hc : a x * (b x * r / a x - 1) = b x * r - a x := by field_simp
      rw [hc] at hm
      rw [Real.log_div h.ne' hbx.ne']
      linarith
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hs
  have hBr : (∑ x ∈ s, b x) * r = ∑ x ∈ s, a x := by rw [hr]; field_simp
  linarith

end LogSum

/-! ## 3. Some modes are swapped for fresh ones -/

section Modes

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ι → Type*} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
variable (g : ∀ i, ProbDist (σ i))

/-- The chance to go from `t` to `s` when the modes in `A` are kept and every other one is swapped for a fresh one. -/
def kern (A : Finset ι) (t s : ∀ i, σ i) : ℝ :=
  ∏ i, if i ∈ A then (if t i = s i then 1 else 0) else (g i).prob (s i)

theorem kern_nonneg (A : Finset ι) (t s : ∀ i, σ i) : 0 ≤ kern g A t s :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> first | exact zero_le_one | exact le_rfl | exact (g i).nonneg _

theorem kern_self_pos (hg : ∀ i x, 0 < (g i).prob x) (A : Finset ι) (s : ∀ i, σ i) : 0 < kern g A s s :=
  Finset.prod_pos fun i _ => by split_ifs <;> first | exact zero_lt_one | exact hg i _ | simp_all

omit [∀ i, DecidableEq (σ i)] in
theorem sum_prod (f : ∀ i, σ i → ℝ) : ∑ s : ∀ i, σ i, ∏ i, f i (s i) = ∏ i, ∑ x, f i x := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem kern_sum (A : Finset ι) (t : ∀ i, σ i) : ∑ s, kern g A t s = 1 := by
  unfold kern
  rw [sum_prod (fun i x => if i ∈ A then (if t i = x then (1 : ℝ) else 0) else (g i).prob x)]
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases h : i ∈ A <;> simp [h, (g i).sum_eq_one]

theorem kern_comp (A C : Finset ι) (u s : ∀ i, σ i) : ∑ t, kern g C u t * kern g A t s = kern g (A ∩ C) u s := by
  unfold kern
  simp_rw [← Finset.prod_mul_distrib]
  rw [sum_prod (fun i x => (if i ∈ C then (if u i = x then (1 : ℝ) else 0) else (g i).prob x) *
    (if i ∈ A then (if x = s i then 1 else 0) else (g i).prob (s i)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hA : i ∈ A <;> by_cases hC : i ∈ C <;> simp [hA, hC, ← Finset.sum_mul, (g i).sum_eq_one]

/-- Every mode outside `A` swapped for a fresh one. -/
def keep (A : Finset ι) (p : ProbDist (∀ i, σ i)) : ProbDist (∀ i, σ i) where
  prob s := ∑ t, p.prob t * kern g A t s
  nonneg s := Finset.sum_nonneg fun t _ => mul_nonneg (p.nonneg t) (kern_nonneg g A t s)
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, kern_sum, mul_one]
    exact p.sum_eq_one

/-- Every mode fresh, and independent of the others. -/
def fresh : ProbDist (∀ i, σ i) where
  prob s := ∏ i, (g i).prob (s i)
  nonneg s := Finset.prod_nonneg fun i _ => (g i).nonneg _
  sum_eq_one := by
    rw [sum_prod (fun i x => (g i).prob x)]
    exact Finset.prod_eq_one fun i _ => (g i).sum_eq_one

theorem keep_keep (A C : Finset ι) (p : ProbDist (∀ i, σ i)) : keep g A (keep g C p) = keep g (A ∩ C) p := by
  ext s
  simp only [keep, Finset.sum_mul, ← kern_comp, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem keep_empty (p : ProbDist (∀ i, σ i)) : keep g ∅ p = fresh g := by
  ext s
  simp [keep, kern, fresh, ← Finset.sum_mul, p.sum_eq_one]

theorem keep_univ (p : ProbDist (∀ i, σ i)) : keep g Finset.univ p = p := by
  ext s
  have h : ∀ t : ∀ i, σ i, kern g Finset.univ t s = if t = s then 1 else 0 := by
    intro t
    by_cases h : t = s
    · simp [kern, h]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp [keep, h]

theorem eq_zero_of_keep (hg : ∀ i x, 0 < (g i).prob x) (A : Finset ι) (p : ProbDist (∀ i, σ i)) (s : ∀ i, σ i)
    (h : (keep g A p).prob s = 0) : p.prob s = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (p.nonneg t) (kern_nonneg g A t s)).1 h s (Finset.mem_univ s)
  exact (mul_eq_zero.1 h1).resolve_right (kern_self_pos g hg A s).ne'

/-- Swapping modes never makes two states easier to tell apart. -/
theorem keep_contracts (A : Finset ι) (p q : ProbDist (∀ i, σ i)) (h : ∀ s, q.prob s = 0 → p.prob s = 0) :
    relEntropy (keep g A p) (keep g A q) ≤ relEntropy p q := by
  have h1 : ∀ s, (keep g A p).prob s * Real.log ((keep g A p).prob s / (keep g A q).prob s) ≤
      ∑ t, kern g A t s * (p.prob t * Real.log (p.prob t / q.prob t)) := by
    intro s
    refine (log_sum Finset.univ (fun t => p.prob t * kern g A t s) (fun t => q.prob t * kern g A t s)
      (fun t _ => mul_nonneg (p.nonneg t) (kern_nonneg g A t s)) (fun t _ => mul_nonneg (q.nonneg t) (kern_nonneg g A t s))
      fun t _ ht => ?_).trans (Finset.sum_le_sum fun t _ => le_of_eq ?_)
    · rcases mul_eq_zero.1 ht with h' | h'
      · rw [h t h', zero_mul]
      · rw [h', mul_zero]
    · rcases eq_or_ne (kern g A t s) 0 with h' | h'
      · simp [h']
      · simp only [mul_div_mul_right _ _ h']; ring
  refine (Finset.sum_le_sum fun s _ => h1 s).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, kern_sum, one_mul]
  rfl

/-- The chance of `keep` against the fresh state depends on the kept modes only. -/
theorem ratio_eq (hg : ∀ i x, 0 < (g i).prob x) (A : Finset ι) (p : ProbDist (∀ i, σ i)) {s t : ∀ i, σ i}
    (h : ∀ i ∈ A, t i = s i) :
    (keep g A p).prob s / (fresh g).prob s = (keep g A p).prob t / (fresh g).prob t := by
  have key : ∀ r : ∀ i, σ i, (keep g A p).prob r / (fresh g).prob r =
      ∑ u, p.prob u * ∏ i, if i ∈ A then (if u i = r i then 1 else 0) / (g i).prob (r i) else 1 := by
    intro r
    simp only [keep, kern, fresh, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A <;> simp [hi, (hg i (r i)).ne']
  rw [key, key]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · simp only [hi, ite_true, h i hi]
  · simp [hi]

/-- What a state holds is what its kept modes hold, and the rest. -/
theorem split (hg : ∀ i x, 0 < (g i).prob x) (A : Finset ι) (p : ProbDist (∀ i, σ i)) :
    relEntropy p (fresh g) = relEntropy p (keep g A p) + relEntropy (keep g A p) (fresh g) := by
  have hf : ∀ s, 0 < (fresh g).prob s := fun s => Finset.prod_pos fun i _ => hg i _
  set L : (∀ i, σ i) → ℝ := fun s => Real.log ((keep g A p).prob s / (fresh g).prob s) with hL
  have h1 : relEntropy p (fresh g) = relEntropy p (keep g A p) + ∑ s, p.prob s * L s := by
    unfold relEntropy
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases eq_or_ne (p.prob s) 0 with h | h
    · simp [h]
    · have hk : (keep g A p).prob s ≠ 0 := fun h' => h (eq_zero_of_keep g hg A p s h')
      rw [hL]
      simp only
      rw [Real.log_div h (hf s).ne', Real.log_div h hk, Real.log_div hk (hf s).ne']
      ring
  have h2 : relEntropy (keep g A p) (fresh g) = ∑ s, p.prob s * L s := by
    change ∑ s, (∑ t, p.prob t * kern g A t s) * L s = _
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : ∀ s, p.prob t * kern g A t s * L s = p.prob t * L t * kern g A t s := by
      intro s
      by_cases h : ∀ i ∈ A, t i = s i
      · rw [hL]; simp only; rw [ratio_eq g hg A p h]; ring
      · push Not at h
        obtain ⟨i, hi, hne⟩ := h
        have : kern g A t s = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hne])
        simp [this]
    simp_rw [this, ← Finset.mul_sum, kern_sum, mul_one]
  rw [h1, h2]

/-- What the modes in `A` hold. -/
def holds (p : ProbDist (∀ i, σ i)) (A : Finset ι) : ℝ := relEntropy (keep g A p) (fresh g)

/-- What one more mode adds. -/
theorem holds_insert (hg : ∀ i x, 0 < (g i).prob x) (p : ProbDist (∀ i, σ i)) (A : Finset ι) (i : ι) :
    holds g p (insert i A) - holds g p A = relEntropy (keep g (insert i A) p) (keep g A p) := by
  have h := split g hg A (keep g (insert i A) p)
  rw [keep_keep, Finset.inter_eq_left.2 (Finset.subset_insert i A)] at h
  unfold holds
  linarith

theorem support_insert (hg : ∀ i x, 0 < (g i).prob x) (p : ProbDist (∀ i, σ i)) (A : Finset ι) (i : ι) (s : ∀ i, σ i)
    (h : (keep g A p).prob s = 0) : (keep g (insert i A) p).prob s = 0 := by
  refine eq_zero_of_keep g hg A _ s ?_
  rwa [keep_keep, Finset.inter_eq_left.2 (Finset.subset_insert i A)]

/-- **Together holds more.** A mode adds at least as much to a larger set as to a smaller one. -/
theorem holds_convex (hg : ∀ i x, 0 < (g i).prob x) (p : ProbDist (∀ i, σ i)) {A C : Finset ι} (h : A ⊆ C) {i : ι} (hi : i ∉ C) :
    holds g p (insert i A) - holds g p A ≤ holds g p (insert i C) - holds g p C := by
  rw [holds_insert g hg, holds_insert g hg]
  have h1 := keep_contracts g (insert i A) (keep g (insert i C) p) (keep g C p) (support_insert g hg p C i)
  rw [keep_keep, keep_keep, Finset.inter_eq_left.2 (Finset.insert_subset_insert i h)] at h1
  have h2 : insert i A ∩ C = A := by
    rw [Finset.insert_inter_of_notMem hi, Finset.inter_eq_left.2 h]
  rwa [h2] at h1

theorem holds_mono (hg : ∀ i x, 0 < (g i).prob x) (p : ProbDist (∀ i, σ i)) (A : Finset ι) (i : ι) :
    holds g p A ≤ holds g p (insert i A) := by
  have h1 := holds_insert g hg p A i
  have h2 := relEntropy_nonneg_of_support _ _ (support_insert g hg p A i)
  linarith

theorem holds_empty (p : ProbDist (∀ i, σ i)) : holds g p ∅ = 0 := by
  rw [holds, keep_empty, relEntropy_self]

variable {K : Type*} [Fintype K]

/-- The modes in `H` are always kept, and each other mode with chance at most `c`. Then what the other modes add falls to the fraction `c` on
average. The modes need not be kept independently of each other. -/
theorem average_kept (hg : ∀ i x, 0 < (g i).prob x) (p : ProbDist (∀ i, σ i)) (w : ProbDist K) (kept : K → Finset ι) {H : Finset ι}
    (hH : ∀ k, H ⊆ kept k) {c : ℝ} (hc : ∀ i ∉ H, ∑ k, (if i ∈ kept k then w.prob k else 0) ≤ c) (T : Finset ι) :
    ∑ k, w.prob k * holds g p (kept k ∩ (H ∪ T)) ≤ holds g p H + c * (holds g p (H ∪ T) - holds g p H) := by
  induction T using Finset.induction_on with
  | empty =>
    simp [Finset.inter_eq_right.2 (hH _), ← Finset.sum_mul, w.sum_eq_one]
  | insert i T hi ih =>
    by_cases hiH : i ∈ H
    · rwa [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left T hiH)]
    have hi' : i ∉ H ∪ T := by simp [hiH, hi]
    rw [Finset.union_insert]
    have hm := holds_mono g hg p (H ∪ T) i
    have step : ∀ k, w.prob k * holds g p (kept k ∩ insert i (H ∪ T)) ≤ w.prob k * holds g p (kept k ∩ (H ∪ T)) +
        (if i ∈ kept k then w.prob k else 0) * (holds g p (insert i (H ∪ T)) - holds g p (H ∪ T)) := by
      intro k
      by_cases hA : i ∈ kept k
      · rw [Finset.inter_insert_of_mem hA, ite_eq_left hA, ← mul_add]
        have := holds_convex g hg p (Finset.inter_subset_right : kept k ∩ (H ∪ T) ⊆ H ∪ T) hi'
        exact mul_le_mul_of_nonneg_left (by linarith) (w.nonneg k)
      · rw [Finset.inter_insert_of_notMem hA, ite_eq_right hA]; simp
    refine (Finset.sum_le_sum fun k _ => step k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have := mul_le_mul_of_nonneg_right (hc i hiH) (sub_nonneg.2 hm)
    linarith

/-- The state after the modes in `kept k` have been kept, with chance `w k`. -/
def faded (w : ProbDist K) (kept : K → Finset ι) (p : ProbDist (∀ i, σ i)) : ProbDist (∀ i, σ i) where
  prob s := ∑ k, w.prob k * (keep g (kept k) p).prob s
  nonneg s := Finset.sum_nonneg fun k _ => mul_nonneg (w.nonneg k) ((keep g (kept k) p).nonneg s)
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (keep g _ p).sum_eq_one, mul_one]
    exact w.sum_eq_one

/-- **What is never met is untouched.** The modes in `H` keep their state, and all that joins them to each other. -/
theorem unread_kept (w : ProbDist K) (kept : K → Finset ι) {H : Finset ι} (hH : ∀ k, H ⊆ kept k) (p : ProbDist (∀ i, σ i)) :
    keep g H (faded g w kept p) = keep g H p := by
  ext s
  have h : ∀ k, (keep g H (keep g (kept k) p)).prob s = (keep g H p).prob s := fun k => by
    rw [keep_keep, Finset.inter_eq_left.2 (hH k)]
  have h1 : (keep g H (faded g w kept p)).prob s = ∑ k, w.prob k * (keep g H (keep g (kept k) p)).prob s := by
    simp only [keep, faded, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by ring
  rw [h1]
  simp_rw [h, ← Finset.sum_mul, w.sum_eq_one, one_mul]

/-- **The fade.** What the exposed modes add falls at least by the factor of the one that is kept longest, however the modes are joined. -/
theorem fade (hg : ∀ i x, 0 < (g i).prob x) (w : ProbDist K) (kept : K → Finset ι) {H : Finset ι} (hH : ∀ k, H ⊆ kept k) {c : ℝ}
    (hc : ∀ i ∉ H, ∑ k, (if i ∈ kept k then w.prob k else 0) ≤ c) (p : ProbDist (∀ i, σ i)) :
    relEntropy (faded g w kept p) (fresh g) ≤ holds g p H + c * (relEntropy p (fresh g) - holds g p H) := by
  have hf : ∀ s, 0 < (fresh g).prob s := fun s => Finset.prod_pos fun i _ => hg i _
  have h1 : ∀ s, (faded g w kept p).prob s * Real.log ((faded g w kept p).prob s / (fresh g).prob s) ≤
      ∑ k, w.prob k * ((keep g (kept k) p).prob s * Real.log ((keep g (kept k) p).prob s / (fresh g).prob s)) := by
    intro s
    have h := log_sum Finset.univ (fun k => w.prob k * (keep g (kept k) p).prob s) (fun k => w.prob k * (fresh g).prob s)
      (fun k _ => mul_nonneg (w.nonneg k) ((keep g (kept k) p).nonneg s)) (fun k _ => mul_nonneg (w.nonneg k) (hf s).le)
      (fun k _ h => by rw [(mul_eq_zero.1 h).resolve_right (hf s).ne', zero_mul])
    rw [← Finset.sum_mul, w.sum_eq_one, one_mul] at h
    refine h.trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
    rcases eq_or_ne (w.prob k) 0 with h' | h'
    · simp [h']
    · rw [mul_div_mul_left _ _ h', mul_assoc]
  have h2 := average_kept g hg p w kept hH hc Finset.univ
  have h3 : holds g p Finset.univ = relEntropy p (fresh g) := by rw [holds, keep_univ]
  rw [Finset.union_eq_right.2 (Finset.subset_univ H), h3] at h2
  simp only [Finset.inter_univ] at h2
  refine ((Finset.sum_le_sum fun s _ => h1 s).trans (le_of_eq ?_)).trans h2
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rfl

end Modes

/-! ## 4. The bath that does it -/

section Bath

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ι → Type*} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)] [∀ i, Nonempty (σ i)]
variable {bath : ThermalBath} (E : ∀ i, σ i → ℝ)

/-- The energy of all the modes. -/
def total (s : ∀ i, σ i) : ℝ := ∑ i, E i (s i)

/-- Each mode's thermal state. -/
def thermal (bath : ThermalBath) (i : ι) : ProbDist (σ i) := gibbsDist (E i) (1 / bath.kT)

omit [∀ i, DecidableEq (σ i)] in
theorem fresh_thermal : fresh (thermal E bath) = gibbsDist (total E) (1 / bath.kT) := by
  ext s
  simp only [fresh, thermal, gibbsDist, Finset.prod_div_distrib, partition, total]
  rw [← sum_prod (fun i x => Real.exp (-(1 / bath.kT) * E i x))]
  simp_rw [← Real.exp_sum, Finset.mul_sum]

/-- Modes in `A` from the first, the others from the second. -/
def pick (A : Finset ι) (s b : ∀ i, σ i) : ∀ i, σ i := fun i => if i ∈ A then s i else b i

omit [Fintype ι] [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)] [∀ i, Nonempty (σ i)] in
theorem pick_pick (A : Finset ι) (s b : ∀ i, σ i) : pick A (pick A s b) (pick A b s) = s := by
  funext i
  by_cases h : i ∈ A <;> simp [pick, h]

variable {K : Type*} [Fintype K] [Nonempty K]

/-- The modes outside `kept k` change places with the bath's own. -/
def change (kept : K → Finset ι) : ((∀ i, σ i) × (K × ∀ i, σ i)) ≃ ((∀ i, σ i) × (K × ∀ i, σ i)) :=
  Function.Involutive.toPerm (fun x => (pick (kept x.2.1) x.1 x.2.2, x.2.1, pick (kept x.2.1) x.2.2 x.1)) fun x => by
    simp [pick_pick]

/-- A bath at `k_B T` with one thermal copy of every mode, and a part that says which modes stay. -/
def swapBath (w : ProbDist K) (kept : K → Finset ι) (p : ProbDist (∀ i, σ i)) :
    ReversibleExchange (∀ i, σ i) (K × ∀ i, σ i) bath where
  energy b := -bath.kT * Real.log (w.prob b.1) + total E b.2
  step := change kept
  initial := p

omit [∀ i, DecidableEq (σ i)] in
theorem swapBath_keeps (w : ProbDist K) (kept : K → Finset ι) (p : ProbDist (∀ i, σ i)) :
    KeepsEnergy (swapBath (bath := bath) E w kept p) (total E) := by
  rintro ⟨s, k, b⟩
  set A := kept k with hA
  have h : total E (pick A s b) + total E (pick A b s) = total E s + total E b := by
    simp only [total, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ A <;> simp [pick, h, add_comm]
  change total E (pick A s b) + (-bath.kT * Real.log (w.prob k) + total E (pick A b s)) =
    total E s + (-bath.kT * Real.log (w.prob k) + total E b)
  linarith

omit [∀ i, DecidableEq (σ i)] in
theorem swapBath_before (w : ProbDist K) (hw : ∀ k, 0 < w.prob k) (kept : K → Finset ι) (p : ProbDist (∀ i, σ i)) :
    (swapBath (bath := bath) E w kept p).bathBefore = prodDist w (fresh (thermal E bath)) := by
  have hk := bath.hkT.ne'
  have h1 : ∀ b : K × ∀ i, σ i, Real.exp (-(1 / bath.kT) * (-bath.kT * Real.log (w.prob b.1) + total E b.2)) =
      w.prob b.1 * Real.exp (-(1 / bath.kT) * total E b.2) := by
    intro b
    rw [show -(1 / bath.kT) * (-bath.kT * Real.log (w.prob b.1) + total E b.2) =
      Real.log (w.prob b.1) + -(1 / bath.kT) * total E b.2 by field_simp; ring, Real.exp_add, Real.exp_log (hw _)]
  rw [fresh_thermal]
  ext b
  simp only [ReversibleExchange.bathBefore, swapBath, gibbsDist, partition, prodDist, h1]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, w.sum_eq_one, one_mul, mul_div_assoc]

/-- After the exchange the modes are in the state of section 3. -/
theorem swapBath_final (w : ProbDist K) (hw : ∀ k, 0 < w.prob k) (kept : K → Finset ι) (p : ProbDist (∀ i, σ i)) :
    (swapBath (bath := bath) E w kept p).final = faded (thermal E bath) w kept p := by
  ext s
  have h1 : ∀ A : Finset ι, ∑ b, p.prob (pick A s b) * (fresh (thermal E bath)).prob (pick A b s) =
      ∑ t, p.prob t * kern (thermal E bath) A t s := by
    intro A
    have h2 : ∀ b, p.prob (pick A s b) * (fresh (thermal E bath)).prob (pick A b s) =
        ∑ t, p.prob t * ∏ i, (if t i = pick A s b i then (thermal E bath i).prob (pick A b s i) else 0) := by
      intro b
      rw [Finset.sum_eq_single (pick A s b)]
      · simp [fresh]
      · intro t _ ht
        obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]
      · simp
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have h3 := sum_prod (fun i x => if t i = (if i ∈ A then s i else x) then (thermal E bath i).prob (if i ∈ A then x else s i) else 0)
    refine h3.trans (Finset.prod_congr rfl fun i _ => ?_)
    by_cases hi : i ∈ A
    · by_cases ht : t i = s i <;> simp [hi, ht, (thermal E bath i).sum_eq_one]
    · simp [hi]
  change ∑ b : K × ∀ i, σ i, (prodDist p (swapBath (bath := bath) E w kept p).bathBefore).prob ((change kept).symm (s, b)) = _
  rw [swapBath_before E w hw, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (keep (thermal E bath) (kept k) p).prob s = _ from (h1 (kept k)).symm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change p.prob (pick (kept k) s b) * (w.prob k * (fresh (thermal E bath)).prob (pick (kept k) b s)) = _
  ring

/-- **The fade, from a reversible exchange.** Nothing is assumed about it: the bath's own modes change places with the part's. -/
theorem swapBath_fades (w : ProbDist K) (hw : ∀ k, 0 < w.prob k) (kept : K → Finset ι) (p : ProbDist (∀ i, σ i)) {c : ℝ}
    (hc : ∀ i, ∑ k, (if i ∈ kept k then w.prob k else 0) ≤ c) :
    held bath (total E) (swapBath (bath := bath) E w kept p).final ≤ c * held bath (total E) p := by
  rw [swapBath_final E w hw, held, held, ← fresh_thermal]
  have := fade (thermal E bath) (fun i x => gibbsDist_pos _ _ x) w kept (fun k => Finset.empty_subset _) (fun i _ => hc i) p
  rwa [holds_empty, zero_add, sub_zero] at this

/-- What the modes outside `H` add: their own, and what joins them to each other and to `H`. -/
def adds (bath : ThermalBath) (p : ProbDist (∀ i, σ i)) (H : Finset ι) : ℝ :=
  held bath (total E) p - holds (thermal E bath) p H

theorem adds_nonneg (p : ProbDist (∀ i, σ i)) (H : Finset ι) : 0 ≤ adds E bath p H := by
  have h := split (thermal E bath) (fun i x => gibbsDist_pos _ _ x) H p
  have h1 := relEntropy_nonneg_of_support p (keep (thermal E bath) H p)
    (eq_zero_of_keep _ (fun i x => gibbsDist_pos _ _ x) H p)
  rw [adds, held, ← fresh_thermal, holds]
  linarith

/-- **Relations held unread cost nothing.** The bath never meets the modes in `H`. They keep their state and all they hold, and in a steady
state the work is between `k_B T (1 - c)` and `k_B T` times what the other modes add. So how many unread modes there are, and how much they hold
among themselves, isn't in the bill. What joins an unread mode to an exposed one is. -/
theorem unread_is_free (w : ProbDist K) (hw : ∀ k, 0 < w.prob k) (kept : K → Finset ι) (p : ProbDist (∀ i, σ i)) {H : Finset ι}
    (hH : ∀ k, H ⊆ kept k) {c : ℝ} (hc : ∀ i ∉ H, ∑ k, (if i ∈ kept k then w.prob k else 0) ≤ c) (d : (∀ i, σ i) ≃ (∀ i, σ i))
    (hd : p = (swapBath (bath := bath) E w kept p).final.mapEquiv d) :
    keep (thermal E bath) H (swapBath (bath := bath) E w kept p).final = keep (thermal E bath) H p ∧
      bath.kT * ((1 - c) * adds E bath p H) ≤
        meanEnergy (total E) p - meanEnergy (total E) (swapBath (bath := bath) E w kept p).final ∧
      meanEnergy (total E) p - meanEnergy (total E) (swapBath (bath := bath) E w kept p).final ≤ bath.kT * adds E bath p H := by
  have h0 : keep (thermal E bath) H (swapBath (bath := bath) E w kept p).final = keep (thermal E bath) H p := by
    rw [swapBath_final E w hw, unread_kept _ w kept hH]
  have h1 := (steady (swapBath (bath := bath) E w kept p) (swapBath_keeps E w kept p) d hd).1
  change meanEnergy (total E) p - _ = bath.kT * (held bath (total E) p - _) at h1
  refine ⟨h0, ?_, ?_⟩ <;> rw [h1] <;> refine mul_le_mul_of_nonneg_left ?_ bath.hkT.le
  · have h2 := fade (thermal E bath) (fun i x => gibbsDist_pos _ _ x) w kept hH hc p
    rw [swapBath_final E w hw, adds, held, held, ← fresh_thermal]
    linarith
  · have h2 := adds_nonneg E (bath := bath) (swapBath (bath := bath) E w kept p).final H
    rw [adds, holds, h0] at h2
    rw [adds, holds]
    linarith

/-- With every mode unread there is nothing to pay. -/
theorem all_unread (w : ProbDist K) (hw : ∀ k, 0 < w.prob k) (kept : K → Finset ι) (h : ∀ k, kept k = Finset.univ)
    (p : ProbDist (∀ i, σ i)) : (swapBath (bath := bath) E w kept p).final = p := by
  rw [swapBath_final E w hw]
  ext s
  simp [faded, h, keep_univ, ← Finset.sum_mul, w.sum_eq_one]

end Bath

/-! ## 5. What a power can hold -/

section Ceiling

variable {S B : Type*} [Fintype S] [Fintype B] [Nonempty S] [Nonempty B] {bath : ThermalBath}

/-- **The bill for a run.** Each turn is a drive, then an exchange that leaves at most the fraction `c` of what was held. -/
theorem run (E : S → ℝ) (ρ : ℕ → ProbDist S) (d : ℕ → S ≃ S) (X : ℕ → ReversibleExchange S B bath)
    (h0 : ∀ n, (X n).initial = (ρ n).mapEquiv (d n)) (h1 : ∀ n, ρ (n + 1) = (X n).final) {c : ℝ}
    (hc : ∀ n, held bath E (X n).final ≤ c * held bath E (X n).initial) (N : ℕ) :
    bath.kT * ((1 - c) * ∑ n ∈ Finset.range N, held bath E (X n).initial + held bath E (ρ N) - held bath E (ρ 0)) ≤
      ∑ n ∈ Finset.range N, (meanEnergy E (X n).initial - meanEnergy E (ρ n)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hw := work_eq (bath := bath) E (d N) (ρ N)
    rw [← h0] at hw
    have := mul_le_mul_of_nonneg_left (hc N) bath.hkT.le
    rw [← h1] at this
    rw [hw]
    linarith

/-- **The ceiling.** If at least `R` is held at every turn and the work is at most `P` a turn, then `R ≤ P / (k_B T (1 - c))`. -/
theorem ceiling (E : S → ℝ) (ρ : ℕ → ProbDist S) (d : ℕ → S ≃ S) (X : ℕ → ReversibleExchange S B bath)
    (h0 : ∀ n, (X n).initial = (ρ n).mapEquiv (d n)) (h1 : ∀ n, ρ (n + 1) = (X n).final) {c : ℝ} (hc1 : c < 1)
    (hc : ∀ n, held bath E (X n).final ≤ c * held bath E (X n).initial) {R P : ℝ}
    (hR : ∀ n, R ≤ held bath E (X n).initial)
    (hP : ∀ N, ∑ n ∈ Finset.range N, (meanEnergy E (X n).initial - meanEnergy E (ρ n)) ≤ N * P) :
    R ≤ P / (bath.kT * (1 - c)) := by
  have hk := mul_pos bath.hkT (sub_pos.2 hc1)
  rw [le_div_iff₀ hk]
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (bath.kT * held bath E (ρ 0) / (R * (bath.kT * (1 - c)) - P))
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hN
  have hrun := (run E ρ d X h0 h1 hc N).trans (hP N)
  have hsum : (N : ℝ) * R ≤ ∑ n ∈ Finset.range N, held bath E (X n).initial := by
    have := Finset.card_nsmul_le_sum (Finset.range N) (fun n => held bath E (X n).initial) R fun n _ => hR n
    simpa using this
  have h2 := mul_le_mul_of_nonneg_left hsum hk.le
  have h3 := mul_nonneg bath.hkT.le (held_nonneg (bath := bath) E (ρ N))
  nlinarith

end Ceiling

/-! ## 6. One that keeps going -/

section Example

/-- One mode with two levels, one unit apart. -/
def levels : ∀ _ : Unit, Bool → ℝ := fun _ x => if x then 1 else 0

def unitBath : ThermalBath := ⟨1, one_pos⟩

/-- Kept or swapped, evenly. -/
def even : ProbDist (Finset Unit) := ProbDist.uniform

/-- The chance that the fresh mode is in its upper level. -/
def up : ℝ := (thermal levels unitBath ()).prob true

theorem up_lt : up < 1 / 2 := by
  have h : up = Real.exp (-1) / (Real.exp (-1) + 1) := by
    simp [up, thermal, gibbsDist, partition, levels, unitBath]
  have he : Real.exp (-1) < 1 := by simp
  rw [h, div_lt_div_iff₀ (by positivity) two_pos]
  linarith

theorem up_pos : 0 < up := gibbsDist_pos _ _ _

theorem sum_mode (f : (Unit → Bool) → ℝ) : ∑ s, f s = f (fun _ => true) + f (fun _ => false) := by
  rw [← Equiv.sum_comp (Equiv.funUnique Unit Bool).symm]
  simp
  rfl

/-- The state the drive leaves. More is in the upper level than in the lower. -/
def pumped : ProbDist (Unit → Bool) where
  prob s := if s () then (2 - up) / 3 else (1 + up) / 3
  nonneg s := by have := up_lt; have := up_pos; split_ifs <;> linarith
  sum_eq_one := by rw [sum_mode]; simp; ring

/-- The drive turns the mode over. -/
def turn : (Unit → Bool) ≃ (Unit → Bool) := Function.Involutive.toPerm (fun s i => !s i) fun s => by simp

theorem faded_pumped (s : Unit → Bool) :
    (faded (thermal levels unitBath) even id pumped).prob s = ((fresh (thermal levels unitBath)).prob s + pumped.prob s) / 2 := by
  have h : (Finset.univ : Finset (Finset Unit)) = {∅, Finset.univ} := by decide
  have he : ∀ A, even.prob A = 1 / 2 := fun A => by simp [even, ProbDist.uniform]
  have h0 : (faded (thermal levels unitBath) even id pumped).prob s =
      ∑ A, even.prob A * (keep (thermal levels unitBath) (id A) pumped).prob s := rfl
  rw [h0, h, Finset.sum_pair (by decide), id, id, keep_empty, keep_univ, he, he]
  ring

/-- **A record that is kept going.** One mode, half swapped each turn and turned over by the drive, comes back to the same state, and the
drive does work every turn. -/
theorem keeps_going :
    (swapBath (bath := unitBath) levels even id pumped).initial = (swapBath (bath := unitBath) levels even id pumped).final.mapEquiv turn ∧
      0 < (swapBath (bath := unitBath) levels even id pumped).heat ∧
      0 < held unitBath (total levels) (swapBath (bath := unitBath) levels even id pumped).final := by
  have hw : ∀ A, 0 < even.prob A := fun A => by simp [even, ProbDist.uniform]
  have hf := swapBath_final (bath := unitBath) levels even hw id pumped
  have ht : (fresh (thermal levels unitBath)).prob (fun _ => true) = up := by simp [fresh, up]
  have hb : (fresh (thermal levels unitBath)).prob (fun _ => false) = 1 - up := by
    have := (fresh (thermal levels unitBath)).sum_eq_one
    rw [sum_mode, ht] at this
    linarith
  have h1 : (swapBath (bath := unitBath) levels even id pumped).final.prob (fun _ => true) = (1 + up) / 3 := by
    rw [hf, faded_pumped, ht]; simp [pumped]; ring
  have h2 : (swapBath (bath := unitBath) levels even id pumped).final.prob (fun _ => false) = (2 - up) / 3 := by
    rw [hf, faded_pumped, hb]; simp [pumped]; ring
  refine ⟨?_, ?_, ?_⟩
  · ext s
    change pumped.prob s = (swapBath (bath := unitBath) levels even id pumped).final.prob (fun i => !s i)
    have hs : s = fun _ => s () := rfl
    rw [hs]
    cases s ()
    · exact (by simpa [pumped] using h1.symm)
    · exact (by simpa [pumped] using h2.symm)
  · rw [heat_eq _ (swapBath_keeps levels even id pumped)]
    change 0 < ∑ s, pumped.prob s * total levels s - ∑ s, _ * total levels s
    rw [sum_mode, sum_mode, h1, h2]
    have := up_lt
    simp [pumped, total, levels]
    linarith
  · refine (held_nonneg _ _).lt_of_ne fun h => ?_
    have h3 := (relEntropy_eq_zero_iff _ _ (gibbsDist_pos _ _)).1 h.symm
    rw [← fresh_thermal] at h3
    rw [h3, ht] at h1
    have := up_lt
    linarith

end Example

end

end DimensionalUnification.Upkeep

#print axioms DimensionalUnification.Upkeep.held_advect
#print axioms DimensionalUnification.Upkeep.exchange
#print axioms DimensionalUnification.Upkeep.steady
#print axioms DimensionalUnification.Upkeep.fade
#print axioms DimensionalUnification.Upkeep.swapBath_keeps
#print axioms DimensionalUnification.Upkeep.swapBath_final
#print axioms DimensionalUnification.Upkeep.swapBath_fades
#print axioms DimensionalUnification.Upkeep.unread_is_free
#print axioms DimensionalUnification.Upkeep.run
#print axioms DimensionalUnification.Upkeep.ceiling
#print axioms DimensionalUnification.Upkeep.keeps_going
