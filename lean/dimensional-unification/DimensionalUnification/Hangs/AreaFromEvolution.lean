import DimensionalUnification.Hangs.Together
import DimensionalUnification.Whole

/-!
# Area is the occupation measure of the whole's evolution

The whole's evolution is one line. It comes near every combination of phases of its modes, and it has no position and no metric. A record has an
interval, and so an area. This file shows that the two agree, and nothing is counted.

**Area.**
* `occupation`: the fraction of its orbit that the whole spends with some modes at given phases. This is the occupation measure of the flow.
* `occupation_eq_volume`: read the directions of a record through distinct modes. Then the fraction spent on a patch, of any shape with a boundary
  of measure zero, is its volume over that of a full turn.
* `area_eq_occupation`: **the area of a patch, by the record's own interval, is the fraction of the orbit spent there, times `T²`.** `T` is the
  count in a full turn. It does not matter from what state the orbit starts, or where the patch lies.
* `one_mode_is_not_enough`: a control. Through one mode read twice, the orbit never goes to some of the places.

`RecordCone` compares area with a number of registrations. With three directions or more, the two are equal exactly when the record is synchronised
(`area_counts_iff`). The occupation measure is area whether or not it is.

**The limit on a horizon.** `Capacity` asks of the limit that no place on a horizon is special, in any direction, and `Together` asks that it is one
limit for all horizons. Here the limit is a finite measure on the states of the whole, and all that is asked is that it is invariant under the
whole's evolution.
* `invariant_eq_haar`: **then it is Haar measure, up to a factor.** This is unique ergodicity: the evolution is one line, and it settles endlessly
  many directions. With one mode read twice it would not (`one_mode_not_uniquely_ergodic`).
* `invariant_area`: it is `ν / T²` for each unit of area, whichever modes a patch is read through and wherever it lies. So horizons whose records
  have the same `T` have one strength between them.
* `capacity`, `capacity_most`, `einstein_of_invariant`: so it serves as the limit in the main theorem, with `η = ν / T ^ (m - 1)`.

**What this does and does not remove.** In place of "no place is special" and "one limit for all horizons" stands that the limit belongs to the
whole, and is invariant under its evolution. This is weaker in form: it is about one line and not about every direction. It is as strong in effect
(`of_capacity`).

**Still assumed.**
* That the limit adds, is finite and is not zero; that the most a view can hold goes by this measure; and that the vacuum leaves the least room
  under it.
* The record's interval, which is the same all over the record (`RecordCone`), and that equal steps of a record are equal steps of a phase
  (`place`). So the area is uniform to begin with. `area_eq_occupation` shows that the evolution agrees with it, and does not derive that it is
  uniform.
* That the directions of a record, and of every horizon, are read through distinct modes. `BeatTicks.whole_supplies` reads them so, but the beats of
  one registration among themselves are locked together (`BeatTicks.triangle_not_shared`), and for locked modes the occupation measure is not area.
* The patch is flat and within one full turn. How area changes where light is focused is in `Focusing`, and is not found here in the evolution.
* The evolution is the fixed one of `Whole.flow`. A record reads it here and does not change it, as it does in `Mutual`.

That a line of independent frequencies is equidistributed is Weyl's theorem (1916), and unique ergodicity is well known too.
-/

namespace DimensionalUnification.AreaFromEvolution

open MeasureTheory Filter Topology Set Function
open DimensionalUnification.Whole
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {n : ℕ}

/-! ## 1. The occupation measure of the evolution -/

/-- What a state of the whole shows at the modes `p`. -/
def seen (p : Fin n → Nat.Primes) (θ : State) : Fin n → ModePhase := fun X => θ (p X)

theorem continuous_seen (p : Fin n → Nat.Primes) : Continuous (seen p) := continuous_pi fun X => continuous_apply (p X)

/-- The uniform measure on the phases of `n` modes, of total `1`: Haar measure on the torus. -/
def even (n : ℕ) : Measure (Fin n → ModePhase) := Measure.pi fun _ => AddCircle.haarAddCircle

instance : IsProbabilityMeasure (even n) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
instance : (even n).IsAddHaarMeasure := inferInstanceAs (Measure.IsAddHaarMeasure (Measure.pi _))

/-- Distinct modes are independent and uniform: Haar measure on the whole maps to Haar measure on their torus. -/
theorem map_seen {p : Fin n → Nat.Primes} (hp : Injective p) : haar.map (seen p) = even n := by
  have hm := (continuous_seen p).measurable
  have h1 : IsProbabilityMeasure (haar.map (seen p)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h2 : (haar.map (seen p)).IsAddLeftInvariant := ⟨fun y => by
    have e : (y + ·) ∘ seen p = seen p ∘ (extend p y 0 + ·) := by
      funext θ X
      simp [seen, hp.extend_apply]
    rw [Measure.map_map (measurable_const_add y) hm, e, ← Measure.map_map hm (measurable_const_add _), map_add_left_eq_self]⟩
  have h := Measure.isAddLeftInvariant_eq_smul (haar.map (seen p)) (even n)
  have hc := congrArg (fun μ : Measure (Fin n → ModePhase) => μ univ) h
  simp only [measure_univ, smul_apply] at hc
  rw [h]
  have : Measure.addHaarScalarFactor (haar.map (seen p)) (even n) = 1 := by
    simpa [ENNReal.smul_def] using hc.symm
  rw [this, one_smul]

/-- **The occupation measure**: the fraction of the values of `t` up to `s` for which the whole, from the state `x`, has the modes `p` at phases in
`P`. -/
def occupation (p : Fin n → Nat.Primes) (x : State) (P : Set (Fin n → ModePhase)) (s : ℝ) : ℝ :=
  (volume ((fun t => seen p (x + flow t)) ⁻¹' P ∩ Ioc 0 s)).toReal / s

theorem continuous_path (p : Fin n → Nat.Primes) (x : State) : Continuous fun t => seen p (x + flow t) :=
  (continuous_seen p).comp (continuous_const.add continuous_flow)

/-- The same, as a probability measure on phases. -/
def occupationMeasure (p : Fin n → Nat.Primes) (x : State) (s : ℝ) (hs : 0 < s) : ProbabilityMeasure (Fin n → ModePhase) :=
  ⟨(ENNReal.ofReal s)⁻¹ • (volume.restrict (Ioc 0 s)).map fun t => seen p (x + flow t), ⟨by
    rw [smul_apply, Measure.map_apply (continuous_path p x).measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simpa using hs) ENNReal.ofReal_ne_top⟩⟩

theorem occupationMeasure_apply (p : Fin n → Nat.Primes) (x : State) {s : ℝ} (hs : 0 < s) {P : Set (Fin n → ModePhase)} (hP : MeasurableSet P) :
    ((occupationMeasure p x s hs : Measure (Fin n → ModePhase)) P).toReal = occupation p x P s := by
  change (((ENNReal.ofReal s)⁻¹ • (volume.restrict (Ioc 0 s)).map fun t => seen p (x + flow t)) P).toReal = _
  rw [smul_apply, Measure.map_apply (continuous_path p x).measurable hP,
    Measure.restrict_apply ((continuous_path p x).measurable hP), smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hs.le, occupation, div_eq_inv_mul]

/-- **The orbit is equidistributed over the phases of distinct modes**, from whatever state it starts. -/
theorem occupation_tendsto {p : Fin n → Nat.Primes} (hp : Injective p) (x : State) {P : Set (Fin n → ModePhase)} (hP : MeasurableSet P)
    (h0 : even n (frontier P) = 0) : Tendsto (occupation p x P) atTop (𝓝 (even n P).toReal) := by
  have hpos : ∀ s : ℝ, 0 < max s 1 := fun s => lt_max_of_lt_right one_pos
  let ν : ProbabilityMeasure (Fin n → ModePhase) := ⟨even n, inferInstance⟩
  have lim : Tendsto (fun s => occupationMeasure p x (max s 1) (hpos s)) atTop (𝓝 ν) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    let F : C(State, ℂ) := ⟨fun θ => (f (seen p θ) : ℂ), Complex.continuous_ofReal.comp (f.continuous.comp (continuous_seen p))⟩
    have h := (flow_uniform_haar F).tendsto_at x
    have e1 : ∫ y, F y ∂haar = ((∫ φ, f φ ∂(even n) : ℝ) : ℂ) := by
      rw [← map_seen hp, integral_map (continuous_seen p).aemeasurable f.continuous.aestronglyMeasurable]
      exact integral_ofReal
    have e2 : ∀ s, timeAvg (fun t => F (x + flow t)) s = ((s⁻¹ * ∫ t in (0 : ℝ)..s, f (seen p (x + flow t)) : ℝ) : ℂ) := fun s => by
      rw [timeAvg, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal, Complex.real_smul]
      rfl
    rw [e1] at h
    simp only [e2] at h
    have h' := (Complex.continuous_re.tendsto _).comp h
    simp only [comp_def, Complex.ofReal_re] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hm : max s 1 = s := max_eq_left hs
    have hs0 : 0 < s := one_pos.trans_le hs
    change _ = ∫ φ, f φ ∂((ENNReal.ofReal (max s 1))⁻¹ • (volume.restrict (Ioc 0 (max s 1))).map fun t => seen p (x + flow t))
    rw [hm, integral_smul_measure, integral_map (continuous_path p x).aemeasurable f.continuous.aestronglyMeasurable,
      intervalIntegral.integral_of_le hs0.le, ENNReal.toReal_inv, ENNReal.toReal_ofReal hs0.le, smul_eq_mul]
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' lim (E := P) h0
  have h' := (ENNReal.tendsto_toReal (measure_ne_top (even n) P)).comp h
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  rw [comp_apply, occupationMeasure_apply p x (hpos s) hP, max_eq_left hs]

/-! ## 2. A patch of the record -/

/-- The phases at the place `x` of a record: `x X` steps along `X`, of which `L X` make a full turn. -/
def place (L : Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ModePhase := fun X => ((2 * Real.pi / L X * x X : ℝ) : ModePhase)

/-- One full turn in every direction, from `c` on. -/
def full (c L : Fin n → ℝ) : Set (Fin n → ℝ) := univ.pi fun X => Ioc (c X) (c X + L X)

variable {L : Fin n → ℝ} {c : Fin n → ℝ} {P : Set (Fin n → ℝ)}

theorem continuous_place (L : Fin n → ℝ) : Continuous (place L) :=
  continuous_pi fun X => (AddCircle.continuous_mk' _).comp (continuous_const.mul (continuous_apply X))

/-- Two places show the same phases when they are whole turns apart. -/
theorem place_eq (hL : ∀ X, 0 < L X) {x y : Fin n → ℝ} (h : place L x = place L y) : ∃ k : Fin n → ℤ, ∀ X, x X = y X + k X * L X := by
  have hX : ∀ X, ∃ k : ℤ, x X = y X + k * L X := fun X => by
    have h1 : ((2 * Real.pi / L X * x X - 2 * Real.pi / L X * y X : ℝ) : ModePhase) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact congrFun h X
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).1 h1
    refine ⟨k, ?_⟩
    have := (hL X).ne'
    have := Real.pi_pos.ne'
    rw [zsmul_eq_mul] at hk
    field_simp at hk
    linarith
  exact ⟨fun X => (hX X).choose, fun X => (hX X).choose_spec⟩

theorem injOn_place (hL : ∀ X, 0 < L X) : InjOn (place L) (full c L) := fun x hx y hy h => by
  obtain ⟨k, hk⟩ := place_eq hL h
  funext X
  have hx := hx X (mem_univ X)
  have hy := hy X (mem_univ X)
  have h0 : k X = 0 := by
    have h1 : (k X : ℝ) * L X < 1 * L X := by linarith [hk X, hx.2, hy.1]
    have h2 : (-1 : ℝ) * L X < k X * L X := by linarith [hk X, hx.1, hy.2]
    have h1 := lt_of_mul_lt_mul_right h1 (hL X).le
    have h2 := lt_of_mul_lt_mul_right h2 (hL X).le
    have h1 : k X < 1 := by exact_mod_cast h1
    have h2 : -1 < k X := by exact_mod_cast h2
    omega
  rw [hk X, h0]
  simp

/-- One full turn of one mode, laid along its steps. -/
theorem turn_even {l : ℝ} (hl : 0 < l) (a : ℝ) :
    MeasurePreserving (fun x : ℝ => ((2 * Real.pi / l * x : ℝ) : ModePhase))
      ((ENNReal.ofReal l)⁻¹ • volume.restrict (Ioc a (a + l))) AddCircle.haarAddCircle := by
  have hr : 0 < 2 * Real.pi / l := div_pos Real.two_pi_pos hl
  have hg : Measurable fun x : ℝ => 2 * Real.pi / l * x := measurable_const_mul _
  have hpre : (fun x : ℝ => 2 * Real.pi / l * x) ⁻¹' Ioc (2 * Real.pi / l * a) (2 * Real.pi / l * a + 2 * Real.pi) = Ioc a (a + l) := by
    ext x
    have e : 2 * Real.pi / l * a + 2 * Real.pi = 2 * Real.pi / l * (a + l) := by field_simp
    simp only [mem_preimage, mem_Ioc, e, mul_lt_mul_iff_right₀ hr, mul_le_mul_iff_right₀ hr]
  refine ⟨(AddCircle.measurable_mk').comp hg, ?_⟩
  have h1 : (volume.restrict (Ioc a (a + l))).map (fun x : ℝ => 2 * Real.pi / l * x) =
      ENNReal.ofReal (l / (2 * Real.pi)) • volume.restrict (Ioc (2 * Real.pi / l * a) (2 * Real.pi / l * a + 2 * Real.pi)) := by
    rw [← hpre, ← Measure.restrict_map hg measurableSet_Ioc, Real.map_volume_mul_left hr.ne', Measure.restrict_smul,
      abs_of_pos (inv_pos.2 hr), inv_div]
  have h2 := (AddCircle.measurePreserving_mk (2 * Real.pi) (2 * Real.pi / l * a)).map_eq
  have hcomp : (fun x : ℝ => ((2 * Real.pi / l * x : ℝ) : ModePhase)) = (fun y : ℝ => (y : ModePhase)) ∘ fun x => 2 * Real.pi / l * x := rfl
  have hmk : Measurable fun y : ℝ => (y : ModePhase) := AddCircle.measurable_mk'
  rw [Measure.map_smul, hcomp, ← Measure.map_map hmk hg, h1, Measure.map_smul]
  erw [h2]
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul, smul_smul, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    div_mul_cancel₀ _ Real.two_pi_pos.ne', ENNReal.inv_mul_cancel (by simpa using hl) ENNReal.ofReal_ne_top, one_smul]
  exacts [hmk.aemeasurable, (hmk.comp hg).aemeasurable]

/-- Places in one full turn, evenly weighted. -/
def spread (c L : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun X => (ENNReal.ofReal (L X))⁻¹ • volume.restrict (Ioc (c X) (c X + L X))

theorem spread_eq (hL : ∀ X, 0 < L X) : spread c L = (∏ X, ENNReal.ofReal (L X))⁻¹ • volume.restrict (full c L) := by
  have hne : ∀ X, ENNReal.ofReal (L X) ≠ 0 := fun X => by simpa using hL X
  have hf : ∀ X, IsFiniteMeasure ((ENNReal.ofReal (L X))⁻¹ • volume.restrict (Ioc (c X) (c X + L X))) := fun X =>
    Measure.smul_finite _ (ENNReal.inv_ne_top.2 (hne X))
  refine Measure.pi_eq fun s hs => ?_
  rw [smul_apply, volume_pi, full, Measure.restrict_pi_pi, Measure.pi_pi, smul_eq_mul,
    ENNReal.prod_inv_distrib (fun X _ Y _ _ => Or.inl (hne X)), ← Finset.prod_mul_distrib]
  rfl

theorem place_even (hL : ∀ X, 0 < L X) (c : Fin n → ℝ) : MeasurePreserving (place L) (spread c L) (even n) :=
  measurePreserving_pi _ _ fun X => turn_even (hL X) (c X)

/-- The uniform measure of a patch, by its phases, is its volume over that of a full turn. -/
theorem even_place (hL : ∀ X, 0 < L X) (hP : MeasurableSet P) (h : P ⊆ full c L) :
    even n (place L '' P) = (∏ X, ENNReal.ofReal (L X))⁻¹ * volume P := by
  have hm : MeasurableSet (place L '' P) := hP.image_of_measurable_injOn (continuous_place L).measurable ((injOn_place hL).mono h)
  have hfull : MeasurableSet (full c L) := MeasurableSet.univ_pi fun X => measurableSet_Ioc
  rw [← (place_even hL c).map_eq, Measure.map_apply (continuous_place L).measurable hm, spread_eq hL, smul_apply,
    Measure.restrict_apply ((continuous_place L).measurable hm), smul_eq_mul]
  congr 2
  ext x
  constructor
  · rintro ⟨⟨y, hy, e⟩, hx⟩
    rwa [← injOn_place hL (h hy) hx e]
  · exact fun hx => ⟨mem_image_of_mem _ hx, h hx⟩

/-- A boundary of measure zero has measure zero in its phases. -/
theorem frontier_place (hL : ∀ X, 0 < L X) (h : P ⊆ full c L) (h0 : volume (frontier P) = 0) : even n (frontier (place L '' P)) = 0 := by
  have hbd : Bornology.IsBounded P := (Bornology.IsBounded.pi fun X => Metric.isBounded_Ioc _ _).subset h
  have hK : IsCompact (closure P) := hbd.isCompact_closure
  have hN : IsCompact (frontier P) := hK.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hopen : IsOpenMap (place L) := by
    refine IsOpenMap.piMap (f := fun X (y : ℝ) => ((2 * Real.pi / L X * y : ℝ) : ModePhase)) (fun X => ?_) (by simp)
    exact (QuotientAddGroup.isOpenMap_coe).comp (Homeomorph.mulLeft₀ _ (div_pos Real.two_pi_pos (hL X)).ne').isOpenMap
  have hsub : frontier (place L '' P) ⊆ place L '' frontier P := by
    rintro y ⟨hy, hy'⟩
    have hcl : closure (place L '' P) ⊆ place L '' closure P :=
      closure_minimal (image_mono subset_closure) (hK.image (continuous_place L)).isClosed
    obtain ⟨x, hx, rfl⟩ := hcl hy
    refine ⟨x, ⟨hx, fun hi => hy' ?_⟩, rfl⟩
    exact interior_maximal (image_mono interior_subset) (hopen _ isOpen_interior) (mem_image_of_mem _ hi)
  refine measure_mono_null hsub ?_
  have hm : MeasurableSet (place L '' frontier P) := (hN.image (continuous_place L)).measurableSet
  rw [← (place_even hL c).map_eq, Measure.map_apply (continuous_place L).measurable hm, spread_eq hL, smul_apply, smul_eq_mul]
  refine mul_eq_zero_of_right _ (measure_mono_null (t := ⋃ k : Fin n → ℤ, (fun x => x + fun X => -(k X * L X)) ⁻¹' frontier P) ?_ ?_ |>
    fun h => le_antisymm ((Measure.restrict_apply_le _ _).trans_eq h) bot_le)
  · rintro x ⟨y, hy, e⟩
    obtain ⟨k, hk⟩ := place_eq hL e
    refine mem_iUnion.2 ⟨fun X => -k X, ?_⟩
    have : (x + fun X => -(((-k X : ℤ) : ℝ) * L X)) = y := by
      funext X
      simp [hk X]
    rwa [mem_preimage, this]
  · exact measure_iUnion_null fun k => by rw [measure_preimage_add_right, h0]

/-- **THEOREM** (volume is occupation). Let `n` directions of a record be read through distinct modes, `L X` steps to a full turn. The fraction of
the whole's orbit spent on a patch is its volume, over that of a full turn. -/
theorem occupation_eq_volume {p : Fin n → Nat.Primes} (hp : Injective p) (hL : ∀ X, 0 < L X) (x : State) (hP : MeasurableSet P)
    (h : P ⊆ full c L) (h0 : volume (frontier P) = 0) :
    Tendsto (occupation p x (place L '' P)) atTop (𝓝 ((volume P).toReal / ∏ X, L X)) := by
  have hm : MeasurableSet (place L '' P) := hP.image_of_measurable_injOn (continuous_place L).measurable ((injOn_place hL).mono h)
  have := occupation_tendsto hp x hm (frontier_place hL h h0)
  rwa [even_place hL hP h, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_prod, mul_comm, ← div_eq_mul_inv,
    Finset.prod_congr rfl fun X _ => ENNReal.toReal_ofReal (hL X).le] at this

/-! ## 3. Area -/

theorem frontier_full (c w : Fin n → ℝ) : volume (frontier (full c w)) = 0 :=
  (convex_pi fun X _ => convex_Ioc (c X) (c X + w X)).addHaar_frontier volume

theorem volume_full {w : Fin n → ℝ} (hw : ∀ X, 0 ≤ w X) (c : Fin n → ℝ) : (volume (full c w)).toReal = ∏ X, w X := by
  rw [full, Real.volume_pi_Ioc, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun X _ => by rw [add_sub_cancel_left, ENNReal.toReal_ofReal (hw X)]

theorem full_mono {w : Fin n → ℝ} (hw : ∀ X, w X ≤ L X) : full c w ⊆ full c L :=
  pi_mono fun X _ => Ioc_subset_Ioc_right (by linarith [hw X])

theorem measurableSet_full (c w : Fin n → ℝ) : MeasurableSet (full c w) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc

variable {m : ℕ} {T : ℝ} {N : Fin m → ℝ} {g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}

theorem pair_injective {p : Fin m → Nat.Primes} (hp : Injective p) {X Y : Fin m} (hXY : X ≠ Y) : Injective ![p X, p Y] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [hp.eq_iff]

/-- **THEOREM** (area is occupation). Take a patch of a record, `a` steps by `b`. Its area, by the record's own interval, is the fraction of the
whole's orbit that is spent there, times the square of the count in a full turn. Nothing is counted, no synchronisation is asked, and it does not
matter from what state the orbit starts, or where on the record the patch lies. -/
theorem area_eq_occupation (h : RecordCone.RecordInterval T N g) (h0 : g 0 0 = -1) (hT : 0 < T) (hN : ∀ X, 0 < N X)
    {p : Fin m → Nat.Primes} (hp : Injective p) {X Y : Fin m} (hXY : X ≠ Y) {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ N X) (hb : 0 ≤ b)
    (hb' : b ≤ N Y) (x : State) (c : Fin 2 → ℝ) :
    Tendsto (fun s => T ^ 2 * occupation ![p X, p Y] x (place ![N X, N Y] '' full c ![a, b]) s) atTop
      (𝓝 (RecordCone.area g (Pi.single X.succ a) (Pi.single Y.succ b))) := by
  have hw : ∀ i, (0 : ℝ) ≤ ![a, b] i := by intro i; fin_cases i <;> simpa
  have hw' : ∀ i, ![a, b] i ≤ ![N X, N Y] i := by intro i; fin_cases i <;> simpa
  have hL : ∀ i, 0 < ![N X, N Y] i := by intro i; fin_cases i <;> simp [hN]
  have h1 := (occupation_eq_volume (pair_injective hp hXY) hL x (measurableSet_full c _) (full_mono hw') (frontier_full c _)).const_mul (T ^ 2)
  rw [volume_full hw] at h1
  refine h1.trans_eq ?_
  rw [RecordCone.area_eq h h0 hT hN hXY ha hb]
  congr 1
  have := (hN X).ne'
  have := (hN Y).ne'
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp

/-! ## 4. A limit that the evolution leaves invariant -/

variable {ν : Measure State} [IsFiniteMeasure ν]

/-- **THEOREM** (unique ergodicity). Let a finite measure on the states of the whole be invariant under the whole's evolution. Then it is a multiple
of Haar measure. The evolution is one line, and there are endlessly many directions. -/
theorem invariant_eq_haar (hk : ∀ t, ν.map (flow t + ·) = ν) : ν = ν univ • haar := by
  have inv : ν.IsAddLeftInvariant := ⟨fun y => by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have hG : Continuous fun y : State => ∫ x, f (y + x) ∂ν :=
      continuous_of_dominated (bound := fun _ => ‖f‖) (fun y => (f.continuous.comp (continuous_const_add y)).aestronglyMeasurable)
        (fun y => ae_of_all _ fun x => f.norm_coe_le_norm _) (integrable_const _)
        (ae_of_all _ fun x => f.continuous.comp (continuous_add_const x))
    have hd : Dense (range flow) := (dense_flow_tail 0).mono (image_subset_range _ _)
    have hc : (fun y : State => ∫ x, f (y + x) ∂ν) = fun _ => ∫ x, f x ∂ν := by
      refine hG.ext_on hd continuous_const ?_
      rintro _ ⟨t, rfl⟩
      change ∫ x, f (flow t + x) ∂ν = _
      conv_rhs => rw [← hk t]
      rw [integral_map (measurable_const_add _).aemeasurable f.continuous.aestronglyMeasurable]
    rw [integral_map (measurable_const_add _).aemeasurable f.continuous.aestronglyMeasurable]
    exact congrFun hc y⟩
  have h := Measure.isAddLeftInvariant_eq_smul ν haar
  have hu := congrArg (fun μ : Measure State => μ univ) h
  simp only [smul_apply, measure_univ] at hu
  rw [hu]
  conv_lhs => rw [h]
  rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, mul_one]

/-- What such a limit gives a patch, whichever modes the patch is read through. -/
theorem invariant_patch (hk : ∀ t, ν.map (flow t + ·) = ν) {p : Fin n → Nat.Primes} (hp : Injective p) (hL : ∀ X, 0 < L X)
    (hP : MeasurableSet P) (h : P ⊆ full c L) :
    ν (seen p ⁻¹' (place L '' P)) = ν univ * (∏ X, ENNReal.ofReal (L X))⁻¹ * volume P := by
  have hm : MeasurableSet (place L '' P) := hP.image_of_measurable_injOn (continuous_place L).measurable ((injOn_place hL).mono h)
  conv_lhs => rw [invariant_eq_haar hk]
  rw [smul_apply, ← Measure.map_apply (continuous_seen p).measurable hm, map_seen hp, even_place hL hP h, smul_eq_mul, mul_assoc]

/-- **THEOREM** (one strength for every horizon). Such a limit is `ν / T²` for each unit of area, by the record's own interval. It is the same
whichever modes the patch is read through, whatever the extents, and wherever the patch lies. -/
theorem invariant_area (hk : ∀ t, ν.map (flow t + ·) = ν) (h : RecordCone.RecordInterval T N g) (h0 : g 0 0 = -1) (hT : 0 < T)
    (hN : ∀ X, 0 < N X) {p : Fin m → Nat.Primes} (hp : Injective p) {X Y : Fin m} (hXY : X ≠ Y) {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ N X)
    (hb : 0 ≤ b) (hb' : b ≤ N Y) (c : Fin 2 → ℝ) :
    (ν (seen ![p X, p Y] ⁻¹' (place ![N X, N Y] '' full c ![a, b]))).toReal =
      (ν univ).toReal / T ^ 2 * RecordCone.area g (Pi.single X.succ a) (Pi.single Y.succ b) := by
  have hw : ∀ i, (0 : ℝ) ≤ ![a, b] i := by intro i; fin_cases i <;> simpa
  have hw' : ∀ i, ![a, b] i ≤ ![N X, N Y] i := by intro i; fin_cases i <;> simpa
  have hL : ∀ i, 0 < ![N X, N Y] i := by intro i; fin_cases i <;> simp [hN]
  rw [invariant_patch hk (pair_injective hp hXY) hL (measurableSet_full c _) (full_mono hw'), ENNReal.toReal_mul, ENNReal.toReal_mul,
    volume_full hw, ENNReal.toReal_inv, ENNReal.toReal_prod, RecordCone.area_eq h h0 hT hN hXY ha hb]
  have := (hN X).ne'
  have := (hN Y).ne'
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ENNReal.toReal_ofReal (hN _).le]
  field_simp

/-- **The limit on a horizon, from the whole.** -/
def capacity (ν : Measure State) [IsFiniteMeasure ν] (h0 : ν ≠ 0) (L : Fin n → ℝ) (hL : ∀ X, 0 < L X) : Geometry.Capacity n where
  most := (ν univ * (∏ X, ENNReal.ofReal (L X))⁻¹) • volume
  finite := by
    have hne : ∏ X, ENNReal.ofReal (L X) ≠ 0 := Finset.prod_ne_zero_iff.2 fun X _ => by simpa using hL X
    exact ⟨fun K hK => by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (measure_lt_top _ _) (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hne))) hK.measure_lt_top⟩
  even := inferInstance
  something := by
    have h1 : ν univ ≠ 0 := by simpa using h0
    have h2 : (∏ X, ENNReal.ofReal (L X))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.prod_ne_top fun X _ => ENNReal.ofReal_ne_top)
    intro h
    have h3 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) => μ univ) h
    simp only [smul_apply, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply, mul_eq_zero, h1, h2, false_or] at h3
    exact (isOpen_univ.measure_pos volume univ_nonempty).ne' h3

/-- It is what the invariant measure gives each patch, whichever modes the patch is read through. -/
theorem capacity_most (hk : ∀ t, ν.map (flow t + ·) = ν) (h0 : ν ≠ 0) {p : Fin n → Nat.Primes} (hp : Injective p) (hL : ∀ X, 0 < L X)
    (hP : MeasurableSet P) (h : P ⊆ full c L) :
    (capacity ν h0 L hL).most (WithLp.ofLp ⁻¹' P) = ν (seen p ⁻¹' (place L '' P)) := by
  rw [invariant_patch hk hp hL hP h, capacity, smul_apply, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hP.nullMeasurableSet,
    smul_eq_mul]

/-- **THEOREM** (Einstein's equation, with the limit read from the whole). Take the premises of `Together.Gravity`, all but its limit. For the limit
take a finite measure on the states of the whole that is not zero and is invariant under the evolution. Lengths are those of the record's own frame,
in which a full turn is `T` long in every direction (`Together.ReadBy.axes`). Then on every patch the limit is `η = ν / T ^ (m - 1)` times the
volume, whichever distinct modes the patch is read through. And at every null crossing the vacuum leaves the least room under it **exactly when**
Einstein's equation holds, with `G = 1/(4ħη)`. The field `S.limit` plays no part. -/
theorem einstein_of_invariant {pos : 0 < T ∧ ∀ X, 0 < N X} (S : Together.Gravity T N pos) (hm : 2 ≤ m)
    (hk : ∀ t, ν.map (flow t + ·) = ν) (h0 : ν ≠ 0) {η : ℝ} (hη : η = (ν univ).toReal / T ^ (m - 1)) :
    0 < η ∧
      (∀ (p : Fin (m - 1) → Nat.Primes) (c : Fin (m - 1) → ℝ) (P : Set (Fin (m - 1) → ℝ)), Injective p → MeasurableSet P →
        P ⊆ full c (fun _ => T) → (ν (seen p ⁻¹' (place (fun _ => T) '' P))).toReal = η * (volume P).toReal) ∧
      ((∀ q k, S6.IsNull k → Cut.Holds (S.bath q) (S.heat q k) (η * S.area q k)) ↔
        ∃ Λ : ℝ, ∀ a b, Geometry.einsteinTensor S.spacetime.metric a b + Geometry.C Λ * S.spacetime.metric.g a b =
          Geometry.C (8 * Real.pi * S6.newtonG S.ħ η) * S.spacetime.T a b) := by
  have hL : ∀ _ : Fin (m - 1), 0 < T := fun _ => pos.1
  have patch : ∀ (p : Fin (m - 1) → Nat.Primes) (c : Fin (m - 1) → ℝ) (P : Set (Fin (m - 1) → ℝ)), Injective p → MeasurableSet P →
      P ⊆ full c (fun _ => T) → (ν (seen p ⁻¹' (place (fun _ => T) '' P))).toReal = η * (volume P).toReal := fun p c P hp hP h => by
    rw [invariant_patch hk hp hL hP h, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_prod, hη]
    simp only [ENNReal.toReal_ofReal pos.1.le, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [div_eq_mul_inv]
  obtain ⟨η', hη', hA, hE⟩ := Together.einstein_iff (by omega) S.spacetime S.ħ_pos S.κ_pos S.vacuum S.bath S.thermal
    (capacity ν h0 (fun _ => T) hL)
  have hA' : ∀ P : Set (EuclideanSpace ℝ (Fin (m - 1))),
      ((capacity ν h0 (fun _ : Fin (m - 1) => T) hL).most P).toReal = η' * (volume P).toReal := hA
  -- one full turn settles the strength
  have e : η' = η := by
    obtain ⟨p, hp⟩ : ∃ p : Fin (m - 1) → Nat.Primes, Injective p := ⟨_, ((Infinite.natEmbedding Nat.Primes).injective).comp Fin.val_injective⟩
    have hmeas := measurableSet_full (fun _ : Fin (m - 1) => (0 : ℝ)) fun _ => T
    have h1 := patch p _ _ hp hmeas subset_rfl
    rw [← capacity_most hk h0 hp hL hmeas subset_rfl, hA', (PiLp.volume_preserving_ofLp _).measure_preimage hmeas.nullMeasurableSet] at h1
    refine mul_right_cancel₀ ?_ h1
    rw [volume_full fun _ => pos.1.le]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => pos.1.ne'
  subst e
  exact ⟨hη', patch, hE⟩

/-- **As strong as before.** Every limit that `Capacity` allows comes from an invariant measure on the whole. -/
theorem of_capacity (K : Geometry.Capacity n) (hL : ∀ X, 0 < L X) :
    ∃ (ν : Measure State) (_ : IsFiniteMeasure ν) (h0 : ν ≠ 0), (∀ t, ν.map (flow t + ·) = ν) ∧ (capacity ν h0 L hL).most = K.most := by
  have := K.finite
  have := K.even
  have h := Measure.isAddLeftInvariant_eq_smul K.most (volume : Measure (EuclideanSpace ℝ (Fin n)))
  set r := Measure.addHaarScalarFactor K.most (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have hr : r ≠ 0 := fun e => K.something (by rw [h, e, zero_smul])
  have hne : ∏ X, ENNReal.ofReal (L X) ≠ 0 := Finset.prod_ne_zero_iff.2 fun X _ => by simpa using hL X
  have hnt : ∏ X, ENNReal.ofReal (L X) ≠ ∞ := ENNReal.prod_ne_top fun X _ => ENNReal.ofReal_ne_top
  have hc : (r : ℝ≥0∞) * ∏ X, ENNReal.ofReal (L X) ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hnt
  refine ⟨((r : ℝ≥0∞) * ∏ X, ENNReal.ofReal (L X)) • haar, Measure.smul_finite _ hc, fun e => ?_, fun t => ?_, ?_⟩
  · have := congrArg (fun μ : Measure State => μ univ) e
    simp [hr, hne] at this
  · rw [Measure.map_smul, map_add_left_eq_self]
    exact (measurable_const_add _).aemeasurable
  · rw [h, capacity]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [mul_assoc, ENNReal.mul_inv_cancel hne hnt, mul_one]
    rfl

/-! ## 5. One mode is not enough -/

/-- The places from the first half turn by the second half turn. -/
def corner : Set (Fin 2 → ℝ) := full ![0, 1 / 2] ![1 / 2, 1 / 2]

/-- One mode, read in both directions, never shows the phases of that corner. -/
theorem corner_unseen (q : Nat.Primes) (θ : State) : seen ![q, q] θ ∉ place ![1, 1] '' corner := by
  rintro ⟨v, hv, e⟩
  have h0 := hv 0 (mem_univ _)
  have h1 := hv 1 (mem_univ _)
  have e' : place ![1, 1] v 0 = place ![1, 1] v 1 := by rw [e]; rfl
  have e2 : place (fun _ : Fin 1 => (1 : ℝ)) (fun _ => v 0) = place (fun _ => 1) (fun _ => v 1) := by
    funext i
    simpa [place] using e'
  have := congrFun (injOn_place (c := fun _ => 0) (fun _ => one_pos) (fun i _ => ?_) (fun i _ => ?_) e2) 0
  · simp at h0 h1 this
    linarith [h0.2, h1.1]
  · simp at h0 ⊢
    exact ⟨h0.1, by linarith [h0.2]⟩
  · simp at h1 ⊢
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

theorem volume_corner : (volume corner).toReal = 1 / 4 := by
  rw [corner, volume_full (by intro i; fin_cases i <;> norm_num)]
  simp [Fin.prod_univ_two]
  norm_num

/-- **A control.** Read both directions through one mode. The corner has a quarter of the volume, and the orbit never goes there. So it takes
distinct modes for occupation to be area. -/
theorem one_mode_is_not_enough (q : Nat.Primes) (x : State) :
    (∀ s, occupation ![q, q] x (place ![1, 1] '' corner) s = 0) ∧ (volume corner).toReal = 1 / 4 := by
  refine ⟨fun s => ?_, volume_corner⟩
  have : (fun t => seen ![q, q] (x + flow t)) ⁻¹' (place ![1, 1] '' corner) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun t => corner_unseen q _
  rw [occupation, this, empty_inter, measure_empty, ENNReal.toReal_zero, zero_div]

/-- **A second control.** Along the same line a measure can be invariant and not uniform. So it takes distinct modes for one line to settle every
direction. -/
theorem one_mode_not_uniquely_ergodic (q : Nat.Primes) :
    ∃ μ : Measure (Fin 2 → ModePhase), IsProbabilityMeasure μ ∧ (∀ t, μ.map (seen ![q, q] (flow t) + ·) = μ) ∧ μ ≠ even 2 := by
  have hm := (continuous_seen ![q, q]).measurable
  refine ⟨haar.map (seen ![q, q]), (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, fun t => ?_, fun h => ?_⟩
  · have e : (seen ![q, q] (flow t) + ·) ∘ seen ![q, q] = seen ![q, q] ∘ (flow t + ·) := rfl
    rw [Measure.map_map (measurable_const_add _) hm, e, ← Measure.map_map hm (measurable_const_add _), map_add_left_eq_self]
  · have hL : ∀ i, (0 : ℝ) < ![1, 1] i := by intro i; fin_cases i <;> simp
    have hc : MeasurableSet corner := measurableSet_full _ _
    have hsub : corner ⊆ full ![0, 1 / 2] ![1, 1] := full_mono (by intro i; fin_cases i <;> norm_num)
    have hA : MeasurableSet (place ![1, 1] '' corner) :=
      hc.image_of_measurable_injOn (continuous_place _).measurable ((injOn_place hL).mono hsub)
    have h1 : haar.map (seen ![q, q]) (place ![1, 1] '' corner) = 0 := by
      have h0 : seen ![q, q] ⁻¹' (place ![1, 1] '' corner) = ∅ := eq_empty_iff_forall_notMem.2 fun θ => corner_unseen q θ
      rw [Measure.map_apply hm hA, h0, measure_empty]
    rw [h, even_place hL hc hsub] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_mul, volume_corner] at h2
    simp [Fin.prod_univ_two] at h2

end

end DimensionalUnification.AreaFromEvolution

#print axioms DimensionalUnification.AreaFromEvolution.occupation_eq_volume
#print axioms DimensionalUnification.AreaFromEvolution.area_eq_occupation
#print axioms DimensionalUnification.AreaFromEvolution.invariant_eq_haar
#print axioms DimensionalUnification.AreaFromEvolution.invariant_area
#print axioms DimensionalUnification.AreaFromEvolution.einstein_of_invariant
#print axioms DimensionalUnification.AreaFromEvolution.of_capacity
#print axioms DimensionalUnification.AreaFromEvolution.one_mode_is_not_enough
#print axioms DimensionalUnification.AreaFromEvolution.one_mode_not_uniquely_ergodic
