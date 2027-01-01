import Mathlib

/-! Transfer within the homogeneous cone model. The radial spectrum,
choice of ordering and putative semiclassical interpretation are
external arguments in CLOCK_TRANSFER.md. -/
namespace ClockTransfer
noncomputable section
open Complex

def angular (l m n : ℝ) := (m+l*n)^2+n^2

theorem metric (l x y : ℝ) : 0 ≤ x^2+(y-l*x)^2 := by positivity

theorem metric_inverse (l m n : ℝ) :
    let x := m + l*n
    let y := n + l*x
    x^2 + (y-l*x)^2 = angular l m n ∧ x-l*(y-l*x) = m ∧ y-l*x = n := by
  unfold angular
  dsimp only
  constructor
  · ring
  · constructor <;> ring

theorem sectors (l m n : ℝ) (hm : m^2 = 1) (hn : n^2 = 1) :
    angular l m n = 2+l^2+2*l*(m*n) := by
  unfold angular
  nlinarith [congrArg (fun x : ℝ => l^2*x) hn]

theorem tuning (l : ℝ) (he : l^2 = 7/48) (hp : 0 < l) :
    1 < 4*l - 1/4 ∧
    (4*l + 1/4)^2 = angular l 1 1 + 1/4 ∧
    (4*l - 1/4)^2 = angular l 1 (-1) + 1/4 := by
  unfold angular
  refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem separation (l : ℝ) (he : l^2 = 7/48) (hp : 0 < l) :
    Real.sqrt (angular l 1 1 + 1/4) - Real.sqrt (angular l 1 (-1) + 1/4) = 1/2 := by
  obtain ⟨h,h1,h2⟩ := tuning l he hp
  rw [← h1,← h2,Real.sqrt_sq (by linarith : 0 ≤ 4*l+1/4),
    Real.sqrt_sq (by linarith : 0 ≤ 4*l-1/4)]
  ring

theorem necessity (l a b s : ℝ) (ha : a^2 = 9/4+l^2+s+2*l)
    (hb : b^2 = 9/4+l^2+s-2*l) (h : a-b = 1/2) :
    15*l^2 = 35/16+s := by
  have h1 : a+b = 8*l := by nlinarith [congrArg (fun x : ℝ => x*(a+b)) h]
  have h2 : a = 4*l+1/4 := by linarith
  rw [h2] at ha
  linarith

/-- Scalar phase of a tower at a half turn. -/
def phase (n : ℕ) (v : ℝ) : ℂ :=
  Complex.exp (-(2*(n:ℂ)+1+v)*((Real.pi:ℂ)*I))

theorem revival (n : ℕ) (v : ℝ) : phase n v = phase 0 v := by
  unfold phase
  rw [show -(2*(n:ℂ)+1+v)*((Real.pi:ℂ)*I) =
      -((n:ℂ)*(2*Real.pi*I)) + -(2*((0:ℕ):ℂ)+1+v)*((Real.pi:ℂ)*I) by push_cast; ring,
      Complex.exp_add,Complex.exp_neg,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I]
  simp

theorem quadrature (a b : ℝ) (h : a-b = 1/2) :
    phase 0 a = -I * phase 0 b := by
  have he : (a:ℂ) = (b:ℂ)+1/2 := by
    rw [show a = b+1/2 by linarith]
    push_cast
    rfl
  unfold phase
  rw [he,show -(2*((0:ℕ):ℂ)+1+((b:ℂ)+1/2))*(Real.pi*I) =
      -(Real.pi/2*I) + -(2*((0:ℕ):ℂ)+1+(b:ℂ))*(Real.pi*I) by ring,
    Complex.exp_add,Complex.exp_neg,Complex.exp_pi_div_two_mul_I]
  simp


/-- N receiver ports, total angular momentum t and sum of squares z. -/
def form (N C b m t z : ℝ) := (C*m+t/4)^2-(N^2/4+N*b)*m^2+b*z

theorem squares (N C m t z : ℝ) :
    form N C (N/8) m t z =
      (3*t+4*C*m)^2/48 + (16*C^2-9*N^2)*m^2/24 + (N*z-t^2)/8 := by
  unfold form
  ring

theorem positive_form (N C m t z : ℝ) (hn : 0 < N) (hc : 3*N/4 < C)
    (h : t^2 ≤ N*z) (hne : m ≠ 0 ∨ 0 < z) :
    0 < form N C (N/8) m t z := by
  by_cases hm : m = 0
  · have hz := hne.resolve_left (not_not.mpr hm)
    subst m
    unfold form
    nlinarith
  rw [squares]
  have hu : 0 < 16*C^2 - 9*N^2 := by nlinarith
  have hv := mul_pos hu (sq_pos_of_ne_zero hm)
  nlinarith [sq_nonneg (3*t+4*C*m)]

theorem threshold (N C b : ℝ) (hn : 0 < N) (hc : 0 ≤ C)
    (h : 0 < form N C b 1 (-N) N) : 3*N/4 < C := by
  unfold form at h
  by_contra! hg
  nlinarith [mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ C+N/4 by linarith)]

theorem tower (N C b m t : ℝ) (hm : m^2 = 1) (h : 0 ≤ C+m*t/4) :
    Real.sqrt (N^2/4 + form N C b m t N) = C+m*t/4 := by
  rw [show N^2/4 + form N C b m t N = (C+m*t/4)^2 by
        unfold form
        ring_nf
        rw [hm]
        ring, Real.sqrt_sq h]

theorem signed_phase (n : ℕ) (C m t : ℝ) :
    phase n (C+m*t/4) =
      phase 0 C * Complex.exp (-((Real.pi:ℂ)*I)*m*t/4) := by
  rw [revival]
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem tensor_product {ι : Type} (S : Finset ι) (f : ι → ℝ) (n : ℕ) (C m : ℝ) :
    phase n (C+m*(∑ i ∈ S, f i)/4) =
      phase 0 C * ∏ i ∈ S, Complex.exp (-((Real.pi:ℂ)*I)*m*f i/4) := by
  rw [signed_phase,← Complex.exp_sum]
  push_cast
  simp only [← Finset.sum_div,← Finset.mul_sum]

theorem pair_overlap (a b : ℂ) (h : a = -I*b) :
    star a * b + star b * a = 0 := by
  rw [h]
  simp only [star_mul, star_neg, Complex.star_def, Complex.conj_I]
  ring

theorem parity {ι : Type} (S : Finset ι) (x : ι → ℝ) (m : ℝ) :
    (∏ i ∈ S, (m*x i)) = m^S.card * ∏ i ∈ S, x i := by
  rw [Finset.prod_mul_distrib, Finset.prod_const]

theorem odd_parity {ι : Type} (S : Finset ι) (x : ι → ℝ)
    (h : Odd S.card) (h0 : ∏ i ∈ S, x i = 1) :
    (∏ i ∈ S, ((-1 : ℝ)*x i)) = -1 := by
  rw [parity, h0, h.neg_one_pow, mul_one]

theorem even_parity {ι : Type} (S : Finset ι) (x : ι → ℝ)
    (h : Even S.card) (h0 : ∏ i ∈ S, x i = 1) :
    (∏ i ∈ S, ((-1 : ℝ)*x i)) = 1 := by
  rw [parity, h0, h.neg_one_pow, mul_one]

/-- Independent flips of the k disjoint blocks label disjoint translates
of the allowed input words. No independence of the input law is assumed. -/
theorem packing {X A : Type} [Fintype X] [Fintype A] (k : ℕ)
    (applyMask : (Fin k → Bool) → A → X) (decode : X → Fin k → Bool)
    (readable : ∀ s a, decode (applyMask s a) = s)
    (reversible : ∀ s, Function.Injective (applyMask s)) :
    2^k * Fintype.card A ≤ Fintype.card X := by
  let g : ((Fin k → Bool) × A) → X := fun z => applyMask z.1 z.2
  have hg : Function.Injective g := by
    rintro ⟨s,a⟩ ⟨t,b⟩ h
    change applyMask s a = applyMask t b at h
    have he := congrArg decode h
    rw [readable, readable] at he
    subst t
    rw [reversible s h]
  simpa using Fintype.card_le_of_injective g hg

/-- The moment assumptions are satisfied by independent uniform momentum signs. -/
theorem variance {ι : Type} (S : Finset ι) (w t : ι → ℝ) (C m N : ℝ)
    (hm : m^2 = 1) (hw : ∑ i ∈ S, w i = 1)
    (hz : ∑ i ∈ S, w i * t i = 0) (hv : ∑ i ∈ S, w i * t i^2 = N) :
    ∑ i ∈ S, w i * (C + m * t i / 4)^2 = C^2 + N/16 := by
  calc
    _ = ∑ i ∈ S, (C^2*w i + (C*m/2)*(w i*t i) + (m^2/16)*(w i*t i^2)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, hw, hz, hv, hm]
      ring

/-- Given the sector virial evolution, both stresses average to zero. -/
theorem stress {ι : Type} (S : Finset ι) (w r : ι → ℝ) (r₀ a b β ξ : ℝ)
    (hw : ∑ i ∈ S, w i = 1) (hr : ∑ i ∈ S, w i * r i = r₀) :
    let K := fun i => a * (r i - r₀)
    let D := fun i => b * (r i - r₀)
    let E := fun i => K i + β * D i
    (∑ i ∈ S, w i * E i) = 0 ∧
    (∑ i ∈ S, w i * (E i - 4*ξ*(K i + D i/2))) = 0 := by
  have hz (x : ℝ) : ∑ i ∈ S, w i * (x * (r i - r₀)) = 0 := by
    calc
      _ = x * ((∑ i ∈ S, w i*r i) - (∑ i ∈ S, w i)*r₀) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hr, hw]; ring
  dsimp only
  constructor
  · convert hz (a+β*b) using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  · convert hz (a+β*b-4*ξ*(a+b/2)) using 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem recovery (a b : ℂ) (h : a = -I*b) :
    a^2 = -(b^2) ∧ a^4 = b^4 := by
  have h2 : a^2 = -(b^2) := by rw [h, mul_pow, neg_sq, Complex.I_sq, neg_one_mul]
  refine ⟨h2,?_⟩
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul, h2, neg_sq, pow_mul]

/-- Two blocks with 2^j disjoint uniform opportunities. -/
theorem opportunities (j k : ℕ) :
    (2:ℝ)^j / 2^(k+j) = 1/2^k ∧
    (2:ℝ)^j / 2^(k+2*j) = (1/2^k)*(1/2)^j := by
  rw [two_mul, pow_add, pow_add, pow_add, div_pow, one_pow]
  constructor <;> field_simp

theorem miss_bound (p : ℝ) (n : ℕ) (hl : 0 ≤ p) (hu : p ≤ 1) :
    (1-p)^n ≤ 1/(1+n*p) := by
  have h : 1+(n:ℝ)*p ≤ (1+p)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih hl, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg p)]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (1-p)^n * (1+p)^n := mul_le_mul_of_nonneg_left h (pow_nonneg (by linarith) _)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)

theorem coupling_bound (w ξ : ℝ) (h : w^2 = 12*ξ-9/4) :
    w ≤ 4*ξ ∧ (w = 4*ξ ↔ w = 3/2) := by
  constructor
  · nlinarith [sq_nonneg (w-3/2)]
  · constructor <;> intro hh <;> nlinarith

/-- U = M² H times physical volume at preparation.
The input inequality is positivity of the mean tensor kinetic coefficient. -/
theorem capacity (N C v U w ξ : ℝ) (hN : 0 < N) (hc : 3*N/4 < C)
    (hv : v^2 = C^2+N/16) (hp : 0 ≤ v) (hu : 0 < U)
    (hw : w^2 = 12*ξ-9/4) (hf : 2*ξ*(v+1) < w*U) :
    3*N/4+1 < 2*U := by
  have hx : 0 < ξ := by nlinarith
  have h1 : C < v := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right (coupling_bound w ξ hw).1 hu.le
  apply lt_of_lt_of_le (show 3*N/4+1 < v+1 by linarith)
  apply le_of_lt
  apply (mul_lt_mul_iff_right₀ (show 0 < 2*ξ by positivity)).mp
  linarith

/-- An autonomous write at one common radial revival, conditional on the
radial spectral law. The finite angular signs have unit magnitude. -/
theorem fanout {ι : Type} (S : Finset ι) (f : ι → ℝ) (k : ℕ) (C b m : ℝ)
    (hc : 3*(S.card:ℝ)/4 < C) (hm : m^2 = 1) (hf : ∀ i ∈ S, f i ^ 2 = 1) :
    phase k (Real.sqrt ((S.card:ℝ)^2/4 +
      form S.card C b m (∑ i ∈ S, f i) (∑ i ∈ S, f i^2))) =
      phase 0 C * ∏ i ∈ S, Complex.exp (-((Real.pi:ℂ)*I)*m*f i/4) := by
  have hz : ∑ i ∈ S, f i ^ 2 = (S.card:ℝ) := by
    rw [Finset.sum_congr (s₂ := S) (g := fun _ => (1:ℝ)) rfl hf]
    simp
  have ht : -(S.card:ℝ) ≤ m * ∑ i ∈ S, f i := by
    calc
      _ = ∑ _i ∈ S, (-1:ℝ) := by simp
      _ ≤ m * ∑ i ∈ S, f i := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        have h1 : (m*f i)^2 = 1 := by rw [mul_pow, hm, hf i hi, one_mul]
        nlinarith [sq_nonneg (m*f i + 1)]
  rw [hz, tower _ _ _ _ _ hm (by linarith [Nat.cast_nonneg (α := ℝ) S.card]),
    tensor_product]

theorem receiver_phase :
    Complex.exp (-(Real.pi:ℂ)*I/4) = -I * Complex.exp ((Real.pi:ℂ)*I/4) := by
  rw [show -(Real.pi:ℂ)*I/4 = -(Real.pi/2*I) + (Real.pi:ℂ)*I/4 by ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
  simp

open MeasureTheory

/-- If the nested events have stationary probabilities, no integer
can be a new boundary. Apply to "ever by j" or "forever from j". -/
theorem no_boundary {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ℤ → Set Ω) (meas : ∀ j, MeasurableSet (A j))
    (monoA : ∀ j, A j ⊆ A (j+1)) (stat : ∀ j, μ (A (j+1)) = μ (A j)) :
    μ (⋃ j, A (j+1) \ A j) = 0 := by
  apply measure_iUnion_null
  intro j
  rw [measure_sdiff (monoA j) (meas j).nullMeasurableSet (measure_ne_top μ _),
      stat, tsub_self]

theorem no_first {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : ℤ → Set Ω) (meas : ∀ j, MeasurableSet (B j))
    (stat : ∀ j : ℤ, μ (⋃ i ≤ j+1, B i) = μ (⋃ i ≤ j, B i)) :
    μ {x | ∃ j : ℤ, x ∈ B j ∧ ∀ i < j, x ∉ B i} = 0 := by
  let A := fun j : ℤ => ⋃ i ≤ j, B i
  have ha : ∀ j, MeasurableSet (A j) :=
    fun _ => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => meas i
  have hm : ∀ j, A j ⊆ A (j+1) := by
    intro j x h
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨i, by omega,hx⟩
  refine measure_mono_null ?_ (no_boundary μ A ha hm stat)
  rintro x ⟨j,hj,prior⟩
  apply Set.mem_iUnion.mpr
  refine ⟨j-1, Set.mem_iUnion₂.mpr ⟨j, by omega, hj⟩, ?_⟩
  intro h
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp h
  exact prior i (by omega) hx

end
end ClockTransfer

#print axioms ClockTransfer.metric
#print axioms ClockTransfer.metric_inverse
#print axioms ClockTransfer.sectors
#print axioms ClockTransfer.tuning
#print axioms ClockTransfer.separation
#print axioms ClockTransfer.necessity
#print axioms ClockTransfer.revival
#print axioms ClockTransfer.quadrature
#print axioms ClockTransfer.squares
#print axioms ClockTransfer.positive_form
#print axioms ClockTransfer.threshold
#print axioms ClockTransfer.tower
#print axioms ClockTransfer.signed_phase
#print axioms ClockTransfer.tensor_product
#print axioms ClockTransfer.pair_overlap
#print axioms ClockTransfer.parity
#print axioms ClockTransfer.odd_parity
#print axioms ClockTransfer.even_parity
#print axioms ClockTransfer.packing
#print axioms ClockTransfer.variance
#print axioms ClockTransfer.stress
#print axioms ClockTransfer.recovery
#print axioms ClockTransfer.opportunities
#print axioms ClockTransfer.miss_bound
#print axioms ClockTransfer.coupling_bound
#print axioms ClockTransfer.capacity
#print axioms ClockTransfer.fanout
#print axioms ClockTransfer.receiver_phase
#print axioms ClockTransfer.no_boundary
#print axioms ClockTransfer.no_first
