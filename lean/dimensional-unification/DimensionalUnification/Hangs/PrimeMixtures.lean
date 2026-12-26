import DimensionalUnification.Hangs.PrimePairs

/-!
# A slot is a beat; holders that are mixtures (premises 0, 4, 5, 6, 25)

`t` is the parameter of the whole's reversible evolution, not a clock; only phases are used.

**`pair`, upper half.** A slot is an exchange: its legs share one exact phase at some `t ≠ 0`.
NAMED HYPOTHESIS `leg`: the record is not a mode, has no frequency, and keeps the fold's phase
(`signal 1 = 1`, where every mode stands at `t = 0`, premise 5); it reads a holder when the holder
comes back to it. Two primes never come back together (`no_two_return`) and three never align
(`no_triple_aligns`), so a slot has at most two legs (`pair_of_beats`). The lower half, "an
exchange has two distinct ends" (`exchanged`), is assumed. `beats_witness`: `ThreeSlots`' slots.

**Mixture holders** (`M h`, a finite set of prime modes). (i) all modes in one phase: two holders if supports are disjoint (`all_aligned_le_two`),
three if shared (`all_aligned_shared`). (ii) a mode of each two holders in phase: at one value of `t`, disjoint: one pair (`same_t_same_pair`), so
two holders (`one_t_le_two`); each pair at its own `t`: three, even single modes (`own_t_three`), and then the three values are distinct
(`pairwise_needs_distinct_events`). (iii) equal summed signals: three weighted mixtures (`sums_three`); with disjoint supports not settled here.

**READING (assumed input): a registration has one value of `t`; a slot has its own.** Premise 20: waves "have to line up at some point if they are
to create any kind of structure"; so one registration is one event its holders share, at one value of `t`. Premise 6: "Comparing any pair gives an
inside count (what a system registers of itself) and an outside count (what the other registers of it)"; so the record compares itself with each
holder separately, each at its own `t`. This asymmetry is an input. That three holders meeting in pairs make three registrations follows from it,
not from a theorem. `registration_events`: at a registration's shared `t` no holder returns to the fold's phase, and two holders' returns never
share one. `event_witness`: for `2` and `3` the values are `2π/log(3/2)`, `2π/log 2` and `2π/log 3`.
-/

namespace DimensionalUnification.PrimeMixtures

open Complex Finset DimensionalUnification.PrimePairs

/-- **THEOREM**. Two distinct primes never both stand at the fold's phase at `t ≠ 0`. -/
theorem no_two_return {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {t : ℝ} (ht : t ≠ 0)
    (h1 : signal p t = signal 1 t) (h2 : signal q t = signal 1 t) : False := by
  obtain ⟨a, ha⟩ := signal_eq_iff.1 h1
  obtain ⟨b, hb⟩ := signal_eq_iff.1 h2
  simp only [Nat.cast_one, Real.log_one, zero_sub] at ha hb
  have := Fact.mk hq
  have hl : (b : ℝ) * Real.log ((p : ℚ) : ℝ) = a * Real.log ((q : ℚ) : ℝ) := by
    push_cast; refine mul_left_cancel₀ ht ?_; linear_combination (-(b : ℝ)) * ha + a * hb
  have hr := val_rel (by exact_mod_cast hp.pos) (by exact_mod_cast hq.pos) hl q
  simp [val_prime hp, val_prime hq, hpq] at hr; subst hr
  exact mul_ne_zero ht hp.log_pos.ne' (by push_cast at ha; linarith)

/-- **NAMED HYPOTHESIS** (`leg`). Holder `h` is prime mode `mode h`; the record (`none`) keeps
the fold's phase, `signal 1 = 1`: it has no frequency. -/
noncomputable def leg {H : Type*} (mode : H → ℕ) (o : Option H) : ℝ → ℂ :=
  signal ((o.map mode).getD 1)

@[simp] theorem leg_none {H : Type*} (mode : H → ℕ) : leg mode none = signal 1 := rfl
@[simp] theorem leg_some {H : Type*} (mode : H → ℕ) (h : H) : leg mode (some h) = signal (mode h) :=
  rfl

/-- **THEOREM** (`pair`, from beats). A slot whose legs are distinct and share one exact phase at
some `t ≠ 0` has exactly two legs. -/
theorem pair_of_beats {H : Type*} [DecidableEq H] {mode : H → ℕ} (hmode : ∀ h, (mode h).Prime)
    (hinj : Function.Injective mode) {S : Finset (Option H)} (exchanged : ∃ a ∈ S, ∃ b ∈ S, a ≠ b)
    (beat : ∃ t : ℝ, t ≠ 0 ∧ ∀ a ∈ S, ∀ b ∈ S, leg mode a t = leg mode b t) : S.card = 2 := by
  refine le_antisymm ?_ (one_lt_card.2 exchanged)
  by_contra hc
  obtain ⟨t, ht, hb⟩ := beat
  -- three legs; at most one is the record, so two are holders, or three
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := (two_lt_card (s := S)).1 (by omega)
  have key : ∀ {u v : H} {w : Option H}, some u ∈ S → some v ∈ S → w ∈ S → u ≠ v →
      w ≠ some u → w ≠ some v → False := by
    intro u v w hu hv hw huv hwu hwv
    cases w with
    | none =>
      exact no_two_return (hmode u) (hmode v) (hinj.ne huv) ht
        (by simpa using hb _ hu _ hw) (by simpa using hb _ hv _ hw)
    | some w =>
      exact no_triple_aligns (hmode u) (hmode v) (hmode w) (hinj.ne huv)
        (hinj.ne fun h => hwu (by rw [h])) (hinj.ne fun h => hwv (by rw [h])) ht
        ⟨by simpa using hb _ hu _ hv, by simpa using hb _ hu _ hw⟩
  rcases x with _ | x
  · obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.1 hxy.symm
    obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 hxz.symm
    exact key hy hz hx (by simpa using hyz) (by simp) (by simp)
  · rcases y with _ | y
    · obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 hyz.symm
      exact key hx hz hy (by simpa using hxz) (by simp) (by simp)
    · exact key hx hy hz (by simpa using hxy) hxz.symm hyz.symm

/-- The record's comparison with prime mode `p`: a label `s ≠ 0` where `p` is back at the fold's phase. -/
def Returns (p : ℕ) (s : ℝ) : Prop := s ≠ 0 ∧ signal p s = signal 1 s

theorem returns {p : ℕ} (hp : p.Prime) : Returns p (2 * Real.pi / Real.log p) :=
  ⟨div_ne_zero (by positivity) hp.log_pos.ne', signal_eq_iff.2 ⟨-1, by field_simp [hp.log_pos.ne']; simp⟩⟩

/-- **THEOREM** (witness). The slots of `ThreeSlots.witness` are beats, holders `2` and `3`. -/
theorem beats_witness : ∀ S ∈ ({{some false, some true}, {some false, none}, {some true, none}} :
    Finset (Finset (Option Bool))), ∃ t : ℝ, t ≠ 0 ∧ ∀ a ∈ S, ∀ b ∈ S,
      leg (fun b : Bool => if b then 3 else 2) a t = leg (fun b : Bool => if b then 3 else 2) b t := by
  simp only [mem_insert, mem_singleton]
  rintro S (rfl | rfl | rfl)
  · obtain ⟨t, ht, h⟩ := pair_aligns Nat.prime_two Nat.prime_three (by norm_num)
    exact ⟨t, ht, by simp [h]⟩
  · obtain ⟨t, ht, h⟩ : ∃ t, Returns 2 t := ⟨_, returns Nat.prime_two⟩; exact ⟨t, ht, by simp [h]⟩
  · obtain ⟨t, ht, h⟩ : ∃ t, Returns 3 t := ⟨_, returns Nat.prime_three⟩; exact ⟨t, ht, by simp [h]⟩

variable {H : Type*}

section

variable [Fintype H]

/-- **THEOREM** (reading (i), disjoint). All modes of all holders in one phase: two holders. -/
theorem all_aligned_le_two {M : H → Finset ℕ} (hne : ∀ h, (M h).Nonempty)
    (hdis : Pairwise (fun a b => Disjoint (M a) (M b))) (hal : Aligned (univ.biUnion M)) : Fintype.card H ≤ 2 :=
  calc Fintype.card H = ∑ _h : H, 1 := by simp
    _ ≤ ∑ h, (M h).card := sum_le_sum fun h _ => (hne h).card_pos
    _ = (univ.biUnion M).card := (card_biUnion fun a _ b _ hab => hdis hab).symm
    _ ≤ 2 := hal.card_le_two

/-- **COUNTEREXAMPLE** (reading (i), shared modes). Three holders `{2}`, `{3}`, `{2,3}`. -/
theorem all_aligned_shared : ∃ M : Fin 3 → Finset ℕ, Function.Injective M ∧
    (∀ h, (M h).Nonempty) ∧ Aligned (univ.biUnion M) := by
  refine ⟨![{2}, {3}, {2, 3}], by decide, by decide, ?_⟩
  rw [show univ.biUnion ![({2} : Finset ℕ), {3}, {2, 3}] = {2, 3} by decide]
  exact (aligned_pair Nat.prime_two Nat.prime_three (by norm_num)).1

end

/-- **THEOREM**. Holders with disjoint prime supports in phase at one value of `t` `t ≠ 0`: one pair. -/
theorem same_t_same_pair {M : H → Finset ℕ} (hpr : ∀ h, ∀ p ∈ M h, p.Prime)
    (hdis : Pairwise (fun a b => Disjoint (M a) (M b))) {a b c d : H} (hab : a ≠ b) (hcd : c ≠ d)
    {p q r s : ℕ} (hp : p ∈ M a) (hq : q ∈ M b) (hr : r ∈ M c) (hs : s ∈ M d) {t : ℝ} (ht : t ≠ 0)
    (h1 : signal p t = signal q t) (h2 : signal r t = signal s t) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have same : ∀ {u v : H} {x : ℕ}, x ∈ M u → x ∈ M v → u = v := fun hu hv =>
    by_contra fun h => disjoint_left.1 (hdis h) hu hv
  have hpq : p ≠ q := fun e => hab (same hp (e ▸ hq))
  have hrs : r ≠ s := fun e => hcd (same hr (e ▸ hs))
  have hP := one_pair_per_t (hpr _ _ hp) (hpr _ _ hq) (hpr _ _ hr) (hpr _ _ hs) hpq hrs ht h1 h2
  have hQ := one_pair_per_t (hpr _ _ hq) (hpr _ _ hp) (hpr _ _ hr) (hpr _ _ hs) hpq.symm hrs ht
    h1.symm h2
  rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl
  · exact absurd (same hp hq) hab
  · exact Or.inl ⟨same hp hr, same hq hs⟩
  · exact Or.inr ⟨same hp hs, same hq hr⟩
  · exact absurd (same hp hq) hab

/-- **THEOREM** (reading (ii), one value of `t`, disjoint). Two holders. -/
theorem one_t_le_two [Fintype H] {M : H → Finset ℕ} (hpr : ∀ h, ∀ p ∈ M h, p.Prime)
    (hdis : Pairwise (fun a b => Disjoint (M a) (M b))) {t : ℝ} (ht : t ≠ 0)
    (hal : ∀ h h', h ≠ h' → ∃ p ∈ M h, ∃ q ∈ M h', signal p t = signal q t) :
    Fintype.card H ≤ 2 := by
  by_contra hc
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := (Fintype.two_lt_card_iff (α := H)).1 (by omega)
  obtain ⟨p, hp, q, hq, h1⟩ := hal x y hxy
  obtain ⟨r, hr, s, hs, h2⟩ := hal x z hxz
  rcases same_t_same_pair hpr hdis hxy hxz hp hq hr hs ht h1 h2 with ⟨-, h⟩ | ⟨h, -⟩
  exacts [hyz h, hxz h]

/-- **COUNTEREXAMPLE** (reading (ii), each pair at its own `t`). Single modes `2`, `3`, `5`. -/
theorem own_t_three : ∃ M : Fin 3 → Finset ℕ, (∀ h, ∀ p ∈ M h, p.Prime) ∧
    Pairwise (fun a b => Disjoint (M a) (M b)) ∧
    ∀ h h', h ≠ h' → ∃ p ∈ M h, ∃ q ∈ M h', ∃ t : ℝ, t ≠ 0 ∧ signal p t = signal q t := by
  refine ⟨fun h => {![2, 3, 5] h}, fun h p hp => by fin_cases h <;> simp_all <;> norm_num,
    fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all, fun h h' hh => ⟨_, mem_singleton_self _,
    _, mem_singleton_self _, pair_aligns ?_ ?_ ?_⟩⟩ <;> fin_cases h <;> fin_cases h' <;>
    simp_all <;> norm_num

/-- A weighted mixture of prime modes: its summed signal. -/
noncomputable def mix (M : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ := ∑ p ∈ M, (w p : ℂ) * signal p t

/-- **COUNTEREXAMPLE** (reading (iii)). Holders `{2}`, `{3}` and `½·2 + ½·3` (weights positive,
summing to one) have equal summed signals at one `t ≠ 0`: three holders. -/
theorem sums_three : ∃ t : ℝ, t ≠ 0 ∧ mix {2} (fun _ => 1) t = mix {3} (fun _ => 1) t ∧
    mix {3} (fun _ => 1) t = mix {2, 3} (fun _ => 1 / 2) t := by
  obtain ⟨t, ht, h⟩ := pair_aligns Nat.prime_two Nat.prime_three (by norm_num)
  refine ⟨t, ht, by simp [mix, h], ?_⟩
  rw [mix, mix, sum_pair (by norm_num), sum_singleton, h]; push_cast; ring

/-! ## The values of `t` of one registration -/

/-- Each pair of distinct holders `h, h'` is in phase at its own `t = τ h h' ≠ 0`. -/
def PairwiseAt (M : H → Finset ℕ) (τ : H → H → ℝ) : Prop :=
  ∀ h h', h ≠ h' → τ h h' ≠ 0 ∧ ∃ p ∈ M h, ∃ q ∈ M h', signal p (τ h h') = signal q (τ h h')

/-- **THEOREM** (pairwise needs distinct values of `t`). Three holders pairwise in phase, each pair at its own `t`, use three distinct values.
(Three registrations then follows from the READING.) -/
theorem pairwise_needs_distinct_events {M : H → Finset ℕ} (hpr : ∀ h, ∀ p ∈ M h, p.Prime)
    (hdis : Pairwise (fun a b => Disjoint (M a) (M b))) {τ : H → H → ℝ} (hτ : PairwiseAt M τ)
    {x y z : H} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({τ x y, τ x z, τ y z} : Finset ℝ).card = 3 := by
  have ne : ∀ {a b c d : H}, a ≠ b → c ≠ d → τ a b = τ c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
    fun hab hcd e => by
      obtain ⟨ht, p, hp, q, hq, h1⟩ := hτ _ _ hab
      obtain ⟨-, r, hr, s, hs, h2⟩ := hτ _ _ hcd
      exact same_t_same_pair hpr hdis hab hcd hp hq hr hs ht h1 (e ▸ h2)
  refine card_eq_three.2 ⟨_, _, _, fun e => ?_, fun e => ?_, fun e => ?_, rfl⟩
  · rcases ne hxy hxz e with ⟨-, h⟩ | ⟨h, -⟩
    exacts [hyz h, hxz h]
  · rcases ne hxy hyz e with ⟨h, -⟩ | ⟨h, -⟩
    exacts [hxy h, hxz h]
  · rcases ne hxz hyz e with ⟨h, -⟩ | ⟨h, -⟩
    exacts [hxy h, hxz h]

/-- One registration: a `t ≠ 0` at which all its holders share one phase. -/
def IsEvent {ι : Type*} [Fintype H] {n : ℕ} (P : PrimeRegistration H ι n) (t : ℝ) : Prop :=
  t ≠ 0 ∧ ∀ h h', signal (P.mode h) t = signal (P.mode h') t

/-- **THEOREM** (registration events). A registration has a shared `t`; at it no holder returns
to the fold's phase; two holders' returns never share a `t`. -/
theorem registration_events {ι : Type*} [Fintype H] {n : ℕ} (P : PrimeRegistration H ι n) :
    (∃ t, IsEvent P t) ∧ (∀ t, IsEvent P t → ∀ h h' s, h ≠ h' → Returns (P.mode h) s → s ≠ t) ∧
      ∀ h h' s s', h ≠ h' → Returns (P.mode h) s → Returns (P.mode h') s' → s ≠ s' := by
  have hpr : ∀ h, (P.mode h).Prime := fun h => P.aligned.1 _ (mem_image_of_mem _ (mem_univ h))
  refine ⟨?_, fun t ht h h' s hh hs e => ?_, fun h h' s s' hh hs hs' e => ?_⟩
  · obtain ⟨-, t, ht, hal⟩ := P.aligned
    exact ⟨t, ht, fun h h' => hal _ (mem_image_of_mem _ (mem_univ h)) _
      (mem_image_of_mem _ (mem_univ h'))⟩
  · subst e
    exact no_two_return (hpr h) (hpr h') (P.mode_inj.ne hh) ht.1 hs.2 ((ht.2 h' h).trans hs.2)
  · subst e; exact no_two_return (hpr h) (hpr h') (P.mode_inj.ne hh) hs.1 hs.2 hs'.2

/-- **THEOREM** (witness, `beats_witness`'s slots). Holders `2`, `3`: one shared `t`, two at which they return, all three distinct. -/
theorem event_witness :
    let t := 2 * Real.pi / (Real.log 3 - Real.log 2)
    let s₂ := 2 * Real.pi / Real.log 2
    let s₃ := 2 * Real.pi / Real.log 3
    (t ≠ 0 ∧ signal 2 t = signal 3 t) ∧ Returns 2 s₂ ∧ Returns 3 s₃ ∧
      ({t, s₂, s₃} : Finset ℝ).card = 3 := by
  intro t s₂ s₃
  have l23 := log_ne Nat.prime_two Nat.prime_three (by norm_num)
  push_cast at l23
  have ht : t ≠ 0 ∧ signal 2 t = signal 3 t :=
    ⟨div_ne_zero (by positivity) l23, signal_eq_iff.2 ⟨1, by push_cast; simp only [t]; field_simp⟩⟩
  have h2 : Returns 2 s₂ := by simpa using returns Nat.prime_two
  have h3 : Returns 3 s₃ := by simpa using returns Nat.prime_three
  have ret : ∀ {p q : ℕ} {s : ℝ}, p.Prime → q.Prime → p ≠ q → Returns p s →
      signal p s = signal q s → False := fun hp hq hpq hs e =>
    no_two_return hp hq hpq hs.1 hs.2 (e.symm.trans hs.2)
  refine ⟨ht, h2, h3, card_eq_three.2 ⟨_, _, _, fun e => ?_, fun e => ?_, fun e => ?_, rfl⟩⟩
  · exact ret Nat.prime_two Nat.prime_three (by norm_num) h2 (e ▸ ht.2)
  · exact ret Nat.prime_three Nat.prime_two (by norm_num) h3 (e ▸ ht.2.symm)
  · exact no_two_return Nat.prime_two Nat.prime_three (by norm_num) h2.1 h2.2 (e ▸ h3.2)

end DimensionalUnification.PrimeMixtures

#print axioms DimensionalUnification.PrimeMixtures.no_two_return
#print axioms DimensionalUnification.PrimeMixtures.pair_of_beats
#print axioms DimensionalUnification.PrimeMixtures.beats_witness
#print axioms DimensionalUnification.PrimeMixtures.all_aligned_le_two
#print axioms DimensionalUnification.PrimeMixtures.all_aligned_shared
#print axioms DimensionalUnification.PrimeMixtures.one_t_le_two
#print axioms DimensionalUnification.PrimeMixtures.own_t_three
#print axioms DimensionalUnification.PrimeMixtures.sums_three
#print axioms DimensionalUnification.PrimeMixtures.same_t_same_pair
#print axioms DimensionalUnification.PrimeMixtures.pairwise_needs_distinct_events
#print axioms DimensionalUnification.PrimeMixtures.registration_events
#print axioms DimensionalUnification.PrimeMixtures.event_witness
