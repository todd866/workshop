import Mathlib

/-! CLOCK_ORIGIN.md. Finite competition and a homogeneous law on a countable substrate. -/
namespace ClockOrigin
open MeasureTheory Filter Finset
open scoped ENNReal
noncomputable section

section Arrival
variable {G : Type*} (d : G → G → ℝ) (T : G → ℝ)

def OwnsAll (a : G) : Prop :=
  ∀ x y, y ≠ a → T a + d a x < T y + d y x

theorem own_iff (diag : ∀ x, d x x = 0)
    (triangle : ∀ a b x, d a x ≤ d a b + d b x) (a : G) :
    OwnsAll d T a ↔ ∀ y, y ≠ a → T a + d a y < T y := by
  constructor
  · intro h y hy
    simpa [diag] using h y y hy
  · intro h x y hy
    linarith [triangle a y x, h y hy]

theorem bounded_domain (diag : ∀ x, d x x = 0) {P : ℝ}
    (ht : ∀ x, 0 ≤ T x ∧ T x < P) {x a : G}
    (ha : ∀ y, T a + d a x ≤ T y + d y x) : d a x < P := by
  linarith [ha x, diag x, (ht x).2, (ht a).1]

theorem double_mean (S : Finset G) (a b : G)
    (triangle : ∀ x, d a b ≤ d a x + d x b)
    (balance : ∑ x ∈ S, d a x = ∑ x ∈ S, d x b) :
    S.card * d a b ≤ 2 * ∑ x ∈ S, d a x := by
  have h := sum_le_sum (s := S) (fun x _ => triangle x)
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← balance] at h
  linarith

theorem avoid_upper (S : Finset G) (u : G → ℝ) :
    ∏ x ∈ S, max 0 (1 - u x) ≤ Real.exp (-(∑ x ∈ S, u x)) := by
  rw [← sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => le_max_left _ _) ?_
  intro i _
  exact max_le (Real.exp_pos _).le (by linarith [Real.add_one_le_exp (-u i)])

theorem avoid_lower (S : Finset G) (u : G → ℝ) {m : ℝ}
    (h : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ m) (hm : m < 1) :
    Real.exp (-(∑ i ∈ S, u i)/(1-m)) ≤ ∏ i ∈ S, max 0 (1 - u i) := by
  rw [← sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) ?_
  intro i hi
  obtain ⟨hl,hu⟩ := h i hi
  have hd : 0 < 1-m := by linarith
  rw [neg_div, Real.exp_neg, inv_eq_one_div]
  apply le_trans _ (le_max_right _ _)
  rw [div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))
  field_simp
  nlinarith

theorem envelope {a r u : ℝ} (ha : 0 ≤ a) (har : a ≤ r)
    (hr : r < 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (1-a) * (1-u/(1-r)) ≤ max 0 (1-u-a) ∧
    max 0 (1-u-a) ≤ (1-a)*(1-u) := by
  constructor
  · apply le_trans _ (le_max_right _ _)
    have hd : 0 < 1-r := by linarith
    field_simp
    nlinarith
  · exact max_le (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
end Arrival

section Transport
variable {G Ω : Type*} [Group G] [Countable G] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (owner : Ω → G → G)
    (meas : ∀ x y, MeasurableSet {ω | owner ω x = y})
    (hom : ∀ x y, μ {ω | owner ω x = y} = μ {ω | owner ω 1 = x⁻¹ * y})

include meas hom in
theorem mass_one (a : G) : (∑' x, μ {ω | owner ω x = a}) = 1 := by
  let E := fun y => {ω | owner ω 1 = y}
  have dis : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω hi hj =>
      hij ((show owner ω 1 = i from hi).symm.trans (show owner ω 1 = j from hj))
  have allE : (⋃ y, E y) = Set.univ := by
    ext ω
    simp [E]
  calc
    _ = ∑' x, μ (E (x⁻¹ * a)) := tsum_congr fun x => hom x a
    _ = ∑' x, μ (E x) :=
      ((Equiv.inv G).trans (Equiv.mulRight a)).tsum_eq (fun x => μ (E x))
    _ = μ (⋃ y, E y) := (measure_iUnion dis (meas 1)).symm
    _ = 1 := by rw [allE, measure_univ]

include meas hom in
theorem no_infinite_owner : ∀ᵐ ω ∂μ, ∀ a, {x | owner ω x = a}.Finite := by
  rw [ae_all_iff]
  intro a
  have h := measure_limsup_cofinite_eq_zero
    (s := fun x => {ω | owner ω x = a}) (μ := μ)
    (by rw [mass_one owner meas hom a]; exact ENNReal.one_ne_top)
  rw [ae_iff]
  apply measure_mono_null _ h
  intro ω hw
  rw [mem_limsup_iff_frequently_mem]
  intro hn
  apply hw
  simpa using eventually_cofinite.mp hn
end Transport

/-- Rescale the shorter integral back to the unit interval. -/
theorem rescaled (r a v : ℝ) (ha : 0 ≤ a) (har : a ≤ r)
    (hr : r < 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (1-a)*(1-v) ≤ max 0 (1-(1-r)*v-a) ∧
    max 0 (1-v-a) ≤ (1-a)*(1-v) := by
  constructor
  · exact le_trans (by nlinarith [mul_nonneg (sub_nonneg.mpr har) hv] :
      (1-a)*(1-v) ≤ 1-(1-r)*v-a) (le_max_right _ _)
  · exact (envelope ha har hr hv hv').2

theorem rare_limit (q r a : ℕ → ℝ) {θ : ℝ}
    (hr : Tendsto r atTop (nhds 0)) (ha : Tendsto a atTop (nhds θ))
    (hl : ∀ᶠ i in atTop, (1-r i)*Real.exp (-a i/(1-r i)) ≤ q i)
    (hu : ∀ᶠ i in atTop, q i ≤ Real.exp (-a i)) :
    Tendsto q atTop (nhds (Real.exp (-θ))) := by
  have hf := tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))
  have h₁ := hf.sub hr
  have h₂ := h₁.mul (ha.neg.div h₁ (by norm_num)).rexp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h₂) ha.neg.rexp hl hu

/-- Correlated control. A random centre with offsets proportional to distance
    wins everywhere on every unwrapped draw. -/
theorem centre {G : Type*} (d : G → G → ℝ) (a : G) (t : ℝ)
    (diag : ∀ x, d x x = 0) (pos : ∀ x, x ≠ a → 0 < d a x)
    (tri : ∀ i j k, d i k ≤ d i j + d j k) :
    OwnsAll d (fun i => t + 2*d a i) a := by
  apply (own_iff d _ diag tri a).mpr
  intro y hy
  linarith [diag a, pos y hy]

end
end ClockOrigin

#print axioms ClockOrigin.own_iff
#print axioms ClockOrigin.bounded_domain
#print axioms ClockOrigin.double_mean
#print axioms ClockOrigin.avoid_upper
#print axioms ClockOrigin.avoid_lower
#print axioms ClockOrigin.envelope
#print axioms ClockOrigin.mass_one
#print axioms ClockOrigin.no_infinite_owner
#print axioms ClockOrigin.rescaled
#print axioms ClockOrigin.rare_limit
#print axioms ClockOrigin.centre
