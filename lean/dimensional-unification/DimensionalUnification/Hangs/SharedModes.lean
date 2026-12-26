import DimensionalUnification.Hangs.PrimeOscillator
import DimensionalUnification.Hangs.HorizonZeta

/-!
# An interaction through many prime modes, and when it leaves no record

`PrimeOscillator` couples systems to one prime mode for one period. The mode returns to its state, and a geometric phase is left. The periods of two
primes have no common multiple, so with many modes there is no such moment. This file couples to all of them at once, for as long as we like.

**One mode.** Let the coupling be constant and the mode have the frequency `ω`. Write `c = (g/ω)²` for the square of its displacement scale.
* `coupled_evolution`, `tendsto_area`, `tendsto_sum`: at `t` the mode is displaced by `2c (1 - cos ωt)` in the square, and the phase is
  `-c (ωt - sin ωt)`, for a system of coupling strength one.
* `visibility_prod`: what is left in the modes is a record of the systems. Two alternatives whose strengths differ by `δ` keep the visibility
  `exp (-δ² Γ)`, with `Γ` the sum of `c (1 - cos ωt)` over the modes.

**All the prime modes**, with a weight `c p` for each: `decay` is `Γ`, and `phase` is the sum of `c (ωt - sin ωt)`.
* `decay_pos`: once two modes are coupled, the record is never quite gone.
* `decay_recurs`: **but if the weights have a finite sum, it comes as near to gone as we like, at arbitrarily large `t`.** So that the periods have
  no common multiple does not by itself give dissipation.
* `clean_iff`: **fix the total strength of the interaction, `∑ c p log p = 1`. In a limit, no record is left at any `t` exactly when the weight of
  every single mode goes to zero.** `clean_phase`: and then the phase is `t`, as for an interaction with no carrier.
* `fold_is_clean`: weights in proportion to the Boltzmann weights `p^(-β)` do this as `β` comes down to the fold at `1`.
* `fold_decoheres`: **with the coupling to each mode fixed instead, the fold is where the record becomes complete**: `Γ` passes every bound at every
  `t ≠ 0`.

**How this is meant.** Two systems that couple with the strengths `e` and `e'` displace each mode by `e + e'` together, so their joint phase goes by
`2 e e'` times that of a system of strength one, as in `Bind`. An interaction of finite strength can then be carried by the whole and leave no trace
in any of its modes. It has to be spread over endlessly many of them, each coupled as weakly as we like. In the core, Einstein's equation says that
nothing is dissipated. If gravity is carried in this way, that is why it has to be weak in every mode. This is a reading, and is not shown.

**What is known already.** The one-mode formulas are those of the independent boson model. That slow modes take a record while fast ones only give a
phase is well known too. That sums over primes of this kind come from `ζ` is Euler's.

**What is taken.** That systems couple to the modes, all with one displacement direction and a constant strength, and the weights. The step from
finitely many modes to all of them is taken in the exponent: `decay` is a sum over the primes, and no state of all the modes together is built.
**Not shown.** Which weights the whole has: `FiniteEnergy` finds that the energy of the interaction decides between the last two. Why anything
couples. Any distance.
-/

namespace DimensionalUnification.SharedModes

open Filter Topology Set
open DimensionalUnification.Whole DimensionalUnification.Bind DimensionalUnification.PrimeOscillator
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-! ## One mode, coupled for as long as we like -/

/-- Equal displacements by `z`, seen in the rotating frame of a mode that turns by `a` between them. -/
def steps (z : ℂ) (a : ℝ) : ℕ → List ℂ
  | 0 => []
  | n + 1 => Complex.exp (-(a * Complex.I)) ^ n * z :: steps z a n

theorem rotate_zero (x : Mode) : rotate 0 x = x :=
  (rotate 0).injective (by rw [rotate_rotate, add_zero])

theorem go_steps (z : ℂ) (a : ℝ) (n : ℕ) (x : Mode) :
    shared.go (steps z a (n + 1)) x = displace (Complex.exp (-(a * Complex.I)) ^ n * z) (shared.go (steps z a n) x) := rfl

/-- **THEOREM** (constant coupling). Displace the mode and let it turn, `n` times. That is the free turning, after the path `steps`. -/
theorem coupled_evolution (z : ℂ) (a : ℝ) (x : Mode) :
    ∀ n : ℕ, (fun y => rotate a (displace z y))^[n] x = rotate (n * a) (shared.go (steps z a n) x)
  | 0 => by
    have e : shared.go (steps z a 0) x = x := rfl
    rw [e, Nat.cast_zero, zero_mul, rotate_zero, Function.iterate_zero, id]
  | n + 1 => by
    have r : Complex.exp ((n * a : ℝ) * Complex.I) * (Complex.exp (-(a * Complex.I)) ^ n * z) = z := by
      rw [← mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
      push_cast
      rw [show (n : ℂ) * a * Complex.I + n * -(a * Complex.I) = 0 by ring, Complex.exp_zero, one_mul]
    have e : ((n + 1 : ℕ) : ℝ) * a = a + n * a := by push_cast; ring
    rw [Function.iterate_succ_apply', coupled_evolution z a x n, go_steps, e, ← rotate_rotate, rotate_displace (n * a), r]

theorem steps_sum (z : ℂ) (a : ℝ) (n : ℕ) :
    (Complex.exp (-(a * Complex.I)) - 1) * (steps z a n).sum = (Complex.exp (-(a * Complex.I)) ^ n - 1) * z := by
  induction n with
  | zero => simp [steps]
  | succ n ih => rw [steps, List.sum_cons, mul_add, ih]; ring

theorem steps_area (z : ℂ) (a : ℝ) (n : ℕ) (h : Complex.exp (-(a * Complex.I)) ≠ 1) : area (steps z a n) =
    ‖z‖ ^ 2 * ((n - (Complex.exp (-(a * Complex.I)) ^ n - 1) / (Complex.exp (-(a * Complex.I)) - 1)) /
      (conj (Complex.exp (-(a * Complex.I))) - 1)).im := by
  set r := Complex.exp (-(a * Complex.I)) with hr
  have h1 : r - 1 ≠ 0 := sub_ne_zero.2 h
  have h2 : conj r - 1 ≠ 0 := fun e => h1 (by simpa using congrArg conj e)
  have hn : ∀ n : ℕ, r ^ n * conj r ^ n = 1 := fun n => by
    have : r * conj r = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hr, show -(a * Complex.I) = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
      norm_num
    rw [← mul_pow, this, one_pow]
  induction n with
  | zero => simp [steps, area]
  | succ n ih =>
    have s : (steps z a n).sum = (r ^ n - 1) * z / (r - 1) := by rw [eq_div_iff h1, mul_comm]; exact steps_sum z a n
    rw [steps, area, ih, s, symp, ← Complex.im_ofReal_mul, ← Complex.im_ofReal_mul, ← Complex.add_im]
    congr 1
    have hz : (((‖z‖ ^ 2 : ℝ)) : ℂ) = z * conj z := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hz]
    simp only [map_div₀, map_mul, map_sub, map_pow, map_one]
    push_cast
    field_simp
    linear_combination (z * conj z * (r - 1)) * hn n

/-- The displacement scale of a mode, squared: `(g / ω)²`. -/
def scale (g ω : ℝ) : ℝ := (g / ω) ^ 2

theorem tendsto_turn (x : ℝ) : Tendsto (fun n : ℕ => (n : ℂ) * (Complex.exp (-(((x / n : ℝ) : ℂ) * Complex.I)) - 1)) atTop
    (𝓝 (-(x * Complex.I))) := by
  have d : HasDerivAt (fun s : ℝ => Complex.exp (-(((x * s : ℝ) : ℂ) * Complex.I))) (-(x * Complex.I)) 0 := by
    have h : HasDerivAt (fun s : ℝ => -(((x * s : ℝ) : ℂ) * Complex.I)) (-(x * Complex.I)) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul x).ofReal_comp.mul_const Complex.I).fun_neg
      simpa using this
    simpa using h.cexp
  have := d.tendsto_slope_zero_right.comp (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) _ _)
  refine this.congr fun n => ?_
  simp [Function.comp, div_eq_mul_inv]

variable {g ω t : ℝ}

theorem norm_turned (x : ℝ) : ‖Complex.exp (-((x : ℂ) * Complex.I)) - 1‖ ^ 2 = 2 * (1 - Real.cos x) := by
  rw [show -((x : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, Complex.one_re,
    Complex.one_im]
  nlinarith [Real.sin_sq_add_cos_sq x]

theorem im_turned {x : ℝ} (hx : x ≠ 0) :
    ((1 - (Complex.exp (-((x : ℂ) * Complex.I)) - 1) / -((x : ℂ) * Complex.I)) / conj (-((x : ℂ) * Complex.I))).im =
    -((x ^ 2)⁻¹ * (x - Real.sin x)) := by
  have hc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have i : (Complex.exp (-((x : ℂ) * Complex.I))).im = -Real.sin x := by
    rw [show -((x : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  generalize Complex.exp (-((x : ℂ) * Complex.I)) = E at i ⊢
  have e : (1 - (E - 1) / -((x : ℂ) * Complex.I)) / conj (-((x : ℂ) * Complex.I)) = (((x ^ 2)⁻¹ : ℝ) : ℂ) * (1 - E - x * Complex.I) := by
    have q : (E - 1) / -((x : ℂ) * Complex.I) = (E - 1) * Complex.I / x := by
      rw [div_eq_div_iff (neg_ne_zero.2 (mul_ne_zero hc Complex.I_ne_zero)) hc]
      linear_combination ((E - 1) * x) * Complex.I_sq
    rw [q, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg, div_eq_iff (mul_ne_zero hc Complex.I_ne_zero)]
    push_cast
    field_simp
    linear_combination (x : ℂ) * Complex.I_sq
  rw [e, Complex.im_ofReal_mul, Complex.sub_im, Complex.sub_im, i, Complex.one_im, Complex.im_ofReal_mul, Complex.I_im]
  ring

theorem turn_pow (x : ℝ) {n : ℕ} (hn : n ≠ 0) : Complex.exp (-(((x / n : ℝ) : ℂ) * Complex.I)) ^ n = Complex.exp (-((x : ℂ) * Complex.I)) := by
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- The step displacement: `n` of them make `G`. -/
theorem sum_eq (G x : ℝ) {n : ℕ} (hn : n ≠ 0) (h : (n : ℂ) * (Complex.exp (-(((x / n : ℝ) : ℂ) * Complex.I)) - 1) ≠ 0) :
    (steps ((G / n : ℝ) : ℂ) (x / n) n).sum = (G : ℂ) * (Complex.exp (-((x : ℂ) * Complex.I)) - 1) /
      ((n : ℂ) * (Complex.exp (-(((x / n : ℝ) : ℂ) * Complex.I)) - 1)) := by
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have s := steps_sum ((G / n : ℝ) : ℂ) (x / n) n
  rw [turn_pow x hn] at s
  rw [eq_div_iff h]
  have g : (n : ℂ) * ((G / n : ℝ) : ℂ) = G := by push_cast; field_simp
  linear_combination (n : ℂ) * s + (Complex.exp (-((x : ℂ) * Complex.I)) - 1) * g

theorem area_eq (G x : ℝ) {n : ℕ} (hn : n ≠ 0) (h : (n : ℂ) * (Complex.exp (-(((x / n : ℝ) : ℂ) * Complex.I)) - 1) ≠ 0) :
    area (steps ((G / n : ℝ) : ℂ) (x / n) n) = G ^ 2 * ((1 - (Complex.exp (-((x : ℂ) * Complex.I)) - 1) /
      ((n : ℂ) * (Complex.exp (-(((x / n : ℝ) : ℂ) * Complex.I)) - 1))) /
      conj ((n : ℂ) * (Complex.exp (-(((x / n : ℝ) : ℂ) * Complex.I)) - 1))).im := by
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have h1 := right_ne_zero_of_mul h
  rw [steps_area _ _ _ (sub_ne_zero.1 h1), turn_pow x hn, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : conj (Complex.exp (-(((x / n : ℝ) : ℂ) * Complex.I))) - 1 ≠ 0 := fun e => h1 (by simpa using congrArg conj e)
  generalize Complex.exp (-(((x / n : ℝ) : ℂ) * Complex.I)) = r at h1 h2 ⊢
  generalize Complex.exp (-((x : ℂ) * Complex.I)) = E
  have q : (1 - (E - 1) / ((n : ℂ) * (r - 1))) / conj ((n : ℂ) * (r - 1)) =
      ((((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ((n - (E - 1) / (r - 1)) / (conj r - 1)) := by
    rw [map_mul, map_sub, map_one, Complex.conj_natCast]
    push_cast
    field_simp
  rw [q, Complex.im_ofReal_mul, div_pow]
  ring

theorem turned_ne {x : ℝ} (hx : x ≠ 0) : -((x : ℂ) * Complex.I) ≠ 0 :=
  neg_ne_zero.2 (mul_ne_zero (by exact_mod_cast hx) Complex.I_ne_zero)

/-- **THEOREM** (what is left in the mode). Couple with the strength `g` up to `t`, in ever finer steps. -/
theorem tendsto_sum (hω : ω ≠ 0) (ht : t ≠ 0) :
    Tendsto (fun n : ℕ => ‖(steps ((g * t / n : ℝ) : ℂ) (ω * t / n) n).sum‖ ^ 2) atTop (𝓝 (2 * (scale g ω * (1 - Real.cos (ω * t))))) := by
  have hx := turned_ne (mul_ne_zero hω ht)
  have lim := ((tendsto_const_nhds (x := ((g * t : ℝ) : ℂ) * (Complex.exp (-(((ω * t : ℝ) : ℂ) * Complex.I)) - 1))).div
    (tendsto_turn (ω * t)) hx).norm.pow 2
  have val : 2 * (scale g ω * (1 - Real.cos (ω * t))) =
      ‖((g * t : ℝ) : ℂ) * (Complex.exp (-(((ω * t : ℝ) : ℂ) * Complex.I)) - 1) / -(((ω * t : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    rw [norm_div, norm_mul, div_pow, mul_pow, norm_turned, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, scale]
    field_simp
  rw [val]
  refine lim.congr' ?_
  filter_upwards [eventually_ne_atTop 0, (tendsto_turn (ω * t)).eventually_ne hx] with n hn h
  rw [sum_eq _ _ hn h]
  rfl

/-- **THEOREM** (the phase). It has one sign, whatever the sign of the coupling. -/
theorem tendsto_area (hω : ω ≠ 0) (ht : t ≠ 0) :
    Tendsto (fun n : ℕ => area (steps ((g * t / n : ℝ) : ℂ) (ω * t / n) n)) atTop (𝓝 (-(scale g ω * (ω * t - Real.sin (ω * t))))) := by
  have hx := turned_ne (mul_ne_zero hω ht)
  have lim := ((Complex.continuous_im.tendsto _).comp (((tendsto_const_nhds (x := (1 : ℂ))).sub ((tendsto_const_nhds
    (x := Complex.exp (-(((ω * t : ℝ) : ℂ) * Complex.I)) - 1)).div (tendsto_turn (ω * t)) hx)).div
    ((Complex.continuous_conj.tendsto _).comp (tendsto_turn (ω * t))) ((map_ne_zero _).2 hx))).const_mul ((g * t) ^ 2)
  rw [im_turned (mul_ne_zero hω ht)] at lim
  have val : -(scale g ω * (ω * t - Real.sin (ω * t))) = (g * t) ^ 2 * -(((ω * t) ^ 2)⁻¹ * (ω * t - Real.sin (ω * t))) := by
    rw [scale]
    field_simp
  rw [val]
  refine lim.congr' ?_
  filter_upwards [eventually_ne_atTop 0, (tendsto_turn (ω * t)).eventually_ne hx] with n hn h
  rw [area_eq _ _ hn h]
  rfl

/-! ## The record that is left -/

theorem overlap_norm (v w : ℂ) : ‖⟪coherent v, coherent w⟫_ℂ‖ = Real.exp (-(‖v - w‖ ^ 2 / 2)) := by
  rw [overlap, Complex.norm_exp]
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- **THEOREM** (visibility). Two alternatives, of coupling strengths `e` and `e'`, have displaced each of the modes `s`, by `e` and by `e'` times
`A p`. The overlap of what they leave in all those modes is `exp (-(e - e')² Γ)`. -/
theorem visibility_prod {ι : Type*} (s : Finset ι) (A : ι → ℂ) (γ : ι → ℝ) (h : ∀ p ∈ s, ‖A p‖ ^ 2 = 2 * γ p) (e e' : ℝ) :
    ∏ p ∈ s, ‖⟪coherent (e * A p), coherent (e' * A p)⟫_ℂ‖ = Real.exp (-((e - e') ^ 2 * ∑ p ∈ s, γ p)) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [overlap_norm, ← sub_mul, norm_mul, mul_pow, h p hp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  congr 1
  ring

/-! ## All the prime modes -/

/-- The frequency of the mode `p`. -/
abbrev freq (p : Nat.Primes) : ℝ := Real.log (p : ℕ)

theorem log_two_le (p : Nat.Primes) : Real.log 2 ≤ freq p := Real.log_le_log (by norm_num) (by exact_mod_cast p.2.two_le)

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem freq_pos (p : Nat.Primes) : 0 < freq p := log_two_pos.trans_le (log_two_le p)

/-- **The decoherence exponent** `Γ` at `t`, for the weights `c`. -/
def decay (c : Nat.Primes → ℝ) (t : ℝ) : ℝ := ∑' p, c p * (1 - Real.cos (freq p * t))

/-- The phase at `t`, up to its sign. -/
def phase (c : Nat.Primes → ℝ) (t : ℝ) : ℝ := ∑' p, c p * (freq p * t - Real.sin (freq p * t))

variable {c : Nat.Primes → ℝ}

theorem term_nonneg (h0 : ∀ p, 0 ≤ c p) (t : ℝ) (p : Nat.Primes) : 0 ≤ c p * (1 - Real.cos (freq p * t)) :=
  mul_nonneg (h0 p) (sub_nonneg.2 (Real.cos_le_one _))

theorem term_le (h0 : ∀ p, 0 ≤ c p) (t : ℝ) (p : Nat.Primes) : c p * (1 - Real.cos (freq p * t)) ≤ 2 * c p := by
  nlinarith [h0 p, Real.neg_one_le_cos (freq p * t)]

theorem summable_term (h0 : ∀ p, 0 ≤ c p) (hc : Summable c) (t : ℝ) : Summable fun p => c p * (1 - Real.cos (freq p * t)) :=
  .of_nonneg_of_le (term_nonneg h0 t) (term_le h0 t) (hc.mul_left 2)

/-- **THEOREM** (never quite gone). Couple to two different modes. At no `t ≠ 0` are both back where they were. -/
theorem decay_pos (h0 : ∀ p, 0 ≤ c p) (hc : Summable c) {p q : Nat.Primes} (hpq : p ≠ q) (hp : 0 < c p) (hq : 0 < c q) (ht : t ≠ 0) :
    0 < decay c t := by
  by_contra hle
  have z : ∀ r, c r * (1 - Real.cos (freq r * t)) = 0 := fun r => le_antisymm
    (((summable_term h0 hc t).le_tsum r fun s _ => term_nonneg h0 t s).trans (not_lt.1 hle)) (term_nonneg h0 t r)
  have back : ∀ r, 0 < c r → ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = freq r * t := fun r hr =>
    (Real.cos_eq_one_iff _).1 (by linarith [(mul_eq_zero.1 (z r)).resolve_left hr.ne'])
  obtain ⟨a, ha⟩ := back p hp
  obtain ⟨b, hb⟩ := back q hq
  refine HorizonDecoherence.irrational_ratio p.2 q.2 (fun e => hpq (Subtype.ext e)) ⟨a / b, ?_⟩
  have b0 : (b : ℝ) ≠ 0 := fun e => by
    rw [e, zero_mul] at hb
    exact mul_ne_zero (freq_pos q).ne' ht hb.symm
  push_cast
  rw [div_eq_div_iff b0 (freq_pos q).ne']
  have : (2 * Real.pi) * t ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' ht
  refine mul_right_cancel₀ this ?_
  calc (a : ℝ) * freq q * (2 * Real.pi * t) = (a * (2 * Real.pi)) * (freq q * t) := by ring
    _ = freq p * b * (2 * Real.pi * t) := by rw [ha, ← hb]; ring

/-- **THEOREM** (but as near to gone as we like, at arbitrarily large `t`). -/
theorem decay_recurs (h0 : ∀ p, 0 ≤ c p) (hc : Summable c) {ε : ℝ} (hε : 0 < ε) (T : ℝ) : ∃ t ≥ T, decay c t < ε := by
  let L : State → ℝ := fun θ => ∑' p, c p * (1 - ((θ p).toCircle : ℂ).re)
  have cont : Continuous L := by
    refine continuous_tsum (u := fun p => 2 * c p) (fun p => ?_) (hc.mul_left 2) fun p θ => ?_
    · exact continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp (continuous_subtype_val.comp
        (AddCircle.continuous_toCircle.comp (continuous_apply p)))))
    · have := abs_le.1 ((Complex.abs_re_le_norm ((θ p).toCircle : ℂ)).trans_eq (Circle.norm_coe _))
      rw [Real.norm_of_nonneg (mul_nonneg (h0 p) (by linarith))]
      nlinarith [h0 p]
  have zero : L 0 = 0 := by simp [L]
  obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ := (dense_flow_tail T).exists_mem_open (isOpen_Iio.preimage cont) ⟨0, show L 0 < ε by rwa [zero]⟩
  refine ⟨t, ht, lt_of_eq_of_lt (tsum_congr fun p => ?_) h⟩
  have : ((flow t p).toCircle : ℂ).re = Real.cos (freq p * t) := by
    rw [flow, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_self Real.two_pi_pos.ne', one_mul, Complex.exp_ofReal_mul_I_re, mul_comm]
  rw [this]

/-! ## A set strength, shared among many modes -/

theorem summable_of_strength {E : ℝ} (h0 : ∀ p, 0 ≤ c p) (h1 : HasSum (fun p => c p * freq p) E) : Summable c :=
  .of_nonneg_of_le h0 (fun p => by
    rw [← div_eq_inv_mul, le_div_iff₀ log_two_pos]
    exact mul_le_mul_of_nonneg_left (log_two_le p) (h0 p)) (h1.summable.mul_left (Real.log 2)⁻¹)

/-- Only finitely many modes have a frequency below a given one. -/
theorem slow_finite (Ω : ℝ) : {p : Nat.Primes | freq p ≤ Ω}.Finite := by
  refine ((finite_Iic ⌊Real.exp Ω⌋₊).preimage Subtype.val_injective.injOn).subset fun p hp => ?_
  exact Nat.le_floor ((Real.log_le_iff_le_exp (by exact_mod_cast p.2.pos)).1 hp)

theorem total_le (h0 : ∀ p, 0 ≤ c p) (h1 : HasSum (fun p => c p * freq p) 1) {Ω : ℝ} (hΩ : 0 < Ω) :
    ∑' p, c p ≤ ∑ p ∈ (slow_finite Ω).toFinset, c p + 1 / Ω := by
  classical
  have hc := summable_of_strength h0 h1
  rw [← hc.sum_add_tsum_compl (s := (slow_finite Ω).toFinset)]
  gcongr
  rw [← h1.tsum_eq, div_eq_inv_mul, ← tsum_mul_left]
  refine (Summable.tsum_le_tsum (fun p => ?_) (hc.subtype _) ((h1.summable.mul_left Ω⁻¹).subtype _)).trans
    (Summable.tsum_subtype_le _ _ (fun p => by have := h0 p; have := freq_pos p; positivity) (h1.summable.mul_left Ω⁻¹))
  have : Ω < freq p.1 := not_le.1 fun h => p.2 (by simpa using h)
  show c p ≤ Ω⁻¹ * (c p * freq p)
  rw [← div_eq_inv_mul, le_div_iff₀ hΩ]
  exact mul_le_mul_of_nonneg_left this.le (h0 _)

variable {ι : Type*} {l : Filter ι} {C : ι → Nat.Primes → ℝ}

theorem total_vanishes (h0 : ∀ i p, 0 ≤ C i p) (h1 : ∀ i, HasSum (fun p => C i p * freq p) 1) (h : ∀ p, Tendsto (C · p) l (𝓝 0)) :
    Tendsto (fun i => ∑' p, C i p) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (tsum_nonneg (h0 i)), fun ε hε => ?_⟩
  have := tendsto_finsetSum (slow_finite (2 / ε)).toFinset fun p _ => h p
  rw [Finset.sum_const_zero] at this
  filter_upwards [this.eventually_lt_const (half_pos hε)] with i hi
  have := total_le (h0 i) (h1 i) (show 0 < 2 / ε by positivity)
  rw [one_div_div] at this
  linarith

/-- **THEOREM** (when an interaction leaves no record). Fix its total strength. In the limit no record is left, at any `t`, exactly when the weight
of every single mode goes to zero. -/
theorem clean_iff (h0 : ∀ i p, 0 ≤ C i p) (h1 : ∀ i, HasSum (fun p => C i p * freq p) 1) :
    (∀ t, Tendsto (fun i => decay (C i) t) l (𝓝 0)) ↔ ∀ p, Tendsto (C · p) l (𝓝 0) := by
  have hc := fun i => summable_of_strength (h0 i) (h1 i)
  refine ⟨fun h p => ?_, fun h t => ?_⟩
  · refine squeeze_zero (h0 · p) (fun i => ?_) (h (Real.pi / freq p))
    have := (summable_term (h0 i) (hc i) (Real.pi / freq p)).le_tsum p fun s _ => term_nonneg (h0 i) _ s
    rw [mul_div_cancel₀ _ (freq_pos p).ne', Real.cos_pi] at this
    exact le_trans (by linarith [h0 i p]) this
  · have := (total_vanishes h0 h1 h).const_mul 2
    rw [mul_zero] at this
    refine squeeze_zero (fun i => tsum_nonneg (term_nonneg (h0 i) t)) (fun i => ?_) this
    rw [← tsum_mul_left]
    exact (summable_term (h0 i) (hc i) t).tsum_le_tsum (term_le (h0 i) t) ((hc i).mul_left 2)

/-- **THEOREM** (and what is left is the interaction). The phase is then `t`, the total strength times `t`, as if nothing carried it. -/
theorem clean_phase (h0 : ∀ i p, 0 ≤ C i p) (h1 : ∀ i, HasSum (fun p => C i p * freq p) 1) (h : ∀ p, Tendsto (C · p) l (𝓝 0)) (t : ℝ) :
    Tendsto (fun i => phase (C i) t) l (𝓝 t) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (total_vanishes h0 h1 h)
  have hc := summable_of_strength (h0 i) (h1 i)
  have b : ∀ p, ‖C i p * Real.sin (freq p * t)‖ ≤ C i p := fun p => by
    rw [norm_mul, Real.norm_of_nonneg (h0 i p)]
    exact mul_le_of_le_one_right (h0 i p) (Real.abs_sin_le_one _)
  have hs : Summable fun p => C i p * Real.sin (freq p * t) := .of_norm_bounded hc b
  have e : phase (C i) t = t - ∑' p, C i p * Real.sin (freq p * t) := by
    have := ((h1 i).mul_right t).sub hs.hasSum
    rw [one_mul] at this
    rw [← this.tsum_eq]
    exact tsum_congr fun p => by ring
  rw [e, sub_sub_cancel_left, norm_neg]
  exact tsum_of_norm_bounded hc.hasSum b

/-! ## At the fold -/

/-- The Boltzmann weight of the first excited level of the mode `p`. -/
def boltzmann (β : ℝ) (p : Nat.Primes) : ℝ := (p : ℝ) ^ (-β)

theorem boltzmann_pos (β : ℝ) (p : Nat.Primes) : 0 < boltzmann β p := Real.rpow_pos_of_pos (by exact_mod_cast p.2.pos) _

theorem summable_boltzmann {β : ℝ} (h : 1 < β) : Summable (boltzmann β) := Nat.Primes.summable_rpow.2 (by linarith)

theorem summable_strength {β : ℝ} (h : 1 < β) : Summable fun p => boltzmann β p * freq p := by
  have hδ : 0 < (β - 1) / 2 := by linarith
  refine .of_nonneg_of_le (fun p => mul_nonneg (boltzmann_pos β p).le (freq_pos p).le) (fun p => ?_)
    ((summable_boltzmann (β := (β + 1) / 2) (by linarith)).mul_right ((β - 1) / 2)⁻¹)
  have p0 : (0 : ℝ) < p := by exact_mod_cast p.2.pos
  calc boltzmann β p * freq p ≤ boltzmann β p * ((p : ℝ) ^ ((β - 1) / 2) / ((β - 1) / 2)) :=
        mul_le_mul_of_nonneg_left (Real.log_le_rpow_div p0.le hδ) (boltzmann_pos β p).le
    _ = boltzmann ((β + 1) / 2) p * ((β - 1) / 2)⁻¹ := by
        rw [boltzmann, boltzmann, div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add p0]
        congr 2
        ring

theorem above : ∀ᶠ β : ℝ in 𝓝[>] 1, 1 < β := self_mem_nhdsWithin

/-- The total strength for those weights. -/
def strength (β : ℝ) : ℝ := ∑' p, boltzmann β p * freq p

theorem strength_pos {β : ℝ} (h : 1 < β) : 0 < strength β :=
  (summable_strength h).tsum_pos (fun p => (mul_pos (boltzmann_pos β p) (freq_pos p)).le) ⟨2, Nat.prime_two⟩
    (mul_pos (boltzmann_pos β _) (freq_pos _))

/-- It has no bound near the fold. -/
theorem strength_unbounded : Tendsto strength (𝓝[>] 1) atTop := by
  refine tendsto_atTop.2 fun E => ?_
  obtain ⟨s, hs⟩ : ∃ s : Finset Nat.Primes, E < ∑ p ∈ s, boltzmann 1 p * freq p := by
    by_contra! h
    refine Nat.Primes.not_summable_one_div (Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) ((summable_of_sum_le
      (fun p => (mul_pos (boltzmann_pos 1 p) (freq_pos p)).le) h).mul_left (Real.log 2)⁻¹))
    rw [← div_eq_inv_mul, le_div_iff₀ log_two_pos, boltzmann, Real.rpow_neg_one, one_div]
    exact mul_le_mul_of_nonneg_left (log_two_le p) (by positivity)
  have cont : Tendsto (fun β : ℝ => ∑ p ∈ s, boltzmann β p * freq p) (𝓝[>] 1) (𝓝 (∑ p ∈ s, boltzmann 1 p * freq p)) :=
    tendsto_finsetSum s fun p _ => ((Real.continuousAt_const_rpow (by exact_mod_cast p.2.ne_zero)).comp continuousAt_neg).tendsto.mono_left
      nhdsWithin_le_nhds |>.mul_const _
  filter_upwards [cont.eventually_const_lt hs, self_mem_nhdsWithin] with β h1 h2
  exact h1.le.trans ((summable_strength h2).sum_le_tsum s fun p _ => (mul_pos (boltzmann_pos β p) (freq_pos p)).le)

/-- **THEOREM** (the fold is clean). Let the weights go as `p^(-β)`, with the total strength held at one. As `β` comes down to the fold no record is
left at any `t`, and the phase is `t`. -/
theorem fold_is_clean (t : ℝ) : Tendsto (fun β => decay (fun p => boltzmann β p / strength β) t) (𝓝[>] 1) (𝓝 0) ∧
    Tendsto (fun β => phase (fun p => boltzmann β p / strength β) t) (𝓝[>] 1) (𝓝 t) := by
  let C : Ioi (1 : ℝ) → Nat.Primes → ℝ := fun β p => boltzmann β p / strength β
  have h0 : ∀ i p, 0 ≤ C i p := fun i p => div_nonneg (boltzmann_pos _ p).le (strength_pos i.2).le
  have h1 : ∀ i, HasSum (fun p => C i p * freq p) 1 := fun i => by
    have := (summable_strength i.2).hasSum.div_const (strength i)
    rw [show ∑' p, boltzmann i p * freq p = strength i from rfl, div_self (strength_pos i.2).ne'] at this
    exact this.congr_fun fun p => by simp only [C]; ring
  have h : ∀ p, Tendsto (C · p) (comap Subtype.val (𝓝[>] 1)) (𝓝 0) := fun p => by
    have : Tendsto (fun β => boltzmann β p / strength β) (𝓝[>] 1) (𝓝 0) := by
      refine squeeze_zero' (above.mono fun β hβ => div_nonneg (boltzmann_pos _ p).le (strength_pos hβ).le)
        (above.mono fun β hβ => ?_) (tendsto_inv_atTop_zero.comp strength_unbounded)
      have hβ : 1 < β := hβ
      rw [Function.comp, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.2 (strength_pos hβ).le)
        (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.2.one_le) (by linarith))
    exact this.comp tendsto_comap
  have m : map Subtype.val (comap (Subtype.val : Ioi (1 : ℝ) → ℝ) (𝓝[>] 1)) = 𝓝[>] 1 := by
    rw [map_comap, Subtype.range_coe]
    exact inf_eq_left.2 (le_principal_iff.2 self_mem_nhdsWithin)
  constructor
  · rw [← m]; exact tendsto_map'_iff.2 ((clean_iff h0 h1).2 h t)
  · rw [← m]; exact tendsto_map'_iff.2 (clean_phase h0 h1 h t)

theorem norm_log_sub_le {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : ‖-Complex.log (1 - z) - z‖ ≤ ‖z‖ ^ 2 := by
  have := Complex.norm_log_one_add_sub_self_le (z := -z) (by rw [norm_neg]; linarith)
  rw [norm_neg] at this
  rw [← norm_neg, show -(-Complex.log (1 - z) - z) = Complex.log (1 + -z) - -z by rw [← sub_eq_add_neg]; ring]
  refine this.trans ?_
  have : (1 - ‖z‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  nlinarith [sq_nonneg ‖z‖, mul_le_mul_of_nonneg_left this (sq_nonneg ‖z‖)]

theorem norm_cpow (p : Nat.Primes) (s : ℂ) : ‖((p : ℕ) : ℂ) ^ (-s)‖ = boltzmann s.re p := by
  rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re]; rfl

theorem boltzmann_le_half {β : ℝ} (h : 1 ≤ β) (p : Nat.Primes) : boltzmann β p ≤ 1 / 2 := by
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast p.2.one_le
  calc boltzmann β p ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le p1 (by linarith)
    _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast p.2.two_le)

/-- The sum over the primes is the logarithm of `ζ`, but for a bounded part. -/
theorem log_zeta_near {s : ℂ} (hs : 1 < s.re) : |Real.log ‖riemannZeta s‖ - ∑' p : Nat.Primes, (((p : ℕ) : ℂ) ^ (-s)).re| ≤ ∑' p, boltzmann 2 p := by
  have sz : Summable fun p : Nat.Primes => ((p : ℕ) : ℂ) ^ (-s) := .of_norm (by simpa only [norm_cpow] using summable_boltzmann hs)
  have b : ∀ p : Nat.Primes, ‖-Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s)) - ((p : ℕ) : ℂ) ^ (-s)‖ ≤ boltzmann 2 p := fun p => by
    refine (norm_log_sub_le (by rw [norm_cpow]; exact boltzmann_le_half hs.le p)).trans ?_
    rw [norm_cpow, boltzmann, boltzmann, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.2.one_le) (by push_cast; linarith)
  have sd := Summable.of_norm_bounded (summable_boltzmann (by norm_num : (1 : ℝ) < 2)) b
  have sl : Summable fun p : Nat.Primes => -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s)) := (sd.add sz).congr fun p => by ring
  rw [← riemannZeta_eulerProduct_exp_log hs, Complex.norm_exp, Real.log_exp, ← Complex.re_tsum sz, ← Complex.sub_re, ← sl.tsum_sub sz]
  exact (Complex.abs_re_le_norm _).trans (tsum_of_norm_bounded (summable_boltzmann (by norm_num)).hasSum b)

/-- **THEOREM** (with the coupling to each mode fixed, the fold is where the record is complete). Let the weights be `p^(-β)`. As `β` comes down to
the fold, the decoherence exponent passes every bound, at every `t ≠ 0`. -/
theorem fold_decoheres (ht : t ≠ 0) : Tendsto (fun β => decay (boltzmann β) t) (𝓝[>] 1) atTop := by
  let K := ∑' p, boltzmann 2 p
  have s1 : (1 : ℂ) + t * Complex.I ≠ 1 := by simpa using ht
  have near : Tendsto (fun β : ℝ => ‖riemannZeta (β + t * Complex.I)‖) (𝓝[>] 1) (𝓝 ‖riemannZeta (1 + t * Complex.I)‖) := by
    have : ContinuousAt (fun β : ℝ => ‖riemannZeta (β + t * Complex.I)‖) 1 :=
      (ContinuousAt.comp (f := fun β : ℝ => (β : ℂ) + t * Complex.I) (g := riemannZeta)
        (by simpa using (differentiableAt_riemannZeta s1).continuousAt) (by fun_prop)).norm
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have n1 : 0 < ‖riemannZeta (1 + t * Complex.I)‖ := norm_pos_iff.2 (riemannZeta_ne_zero_of_one_le_re (by simp))
  have top : Tendsto (fun β : ℝ => Real.log ‖riemannZeta β‖) (𝓝[>] 1) atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    have e : Tendsto (fun β : ℝ => ‖HorizonZeta.smooth β‖ * (β - 1)⁻¹) (𝓝[>] 1) atTop := by
      refine HorizonZeta.tendsto_smooth.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
      · have : Continuous fun β : ℝ => β - 1 := by fun_prop
        simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
      · exact above.mono fun β h => by simpa using h
    refine e.congr' (above.mono fun β h => ?_)
    have h : 1 < β := h
    have e1 : (β : ℂ) ≠ 1 := by exact_mod_cast h.ne'
    have e2 : ‖(β : ℂ) - 1‖ = β - 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    show ‖HorizonZeta.smooth β‖ * (β - 1)⁻¹ = _
    rw [HorizonZeta.smooth_eq e1, norm_mul, e2, mul_comm, inv_mul_cancel_left₀ (by linarith)]
  have low := ((top.atTop_add ((near.log n1.ne').neg)).atTop_add (tendsto_const_nhds (x := -(2 * K))))
  refine tendsto_atTop_mono' _ (above.mono fun β h => ?_) low
  have h : 1 < β := h
  have re1 : ((β : ℂ) + t * Complex.I).re = β := by simp
  have a := abs_le.1 (log_zeta_near (s := β) (by simpa using h))
  have b := abs_le.1 (log_zeta_near (s := β + t * Complex.I) (by simpa using h))
  have ta : ∀ p : Nat.Primes, (((p : ℕ) : ℂ) ^ (-(β : ℂ))).re = boltzmann β p := fun p => by
    rw [boltzmann, ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity), Complex.ofReal_re]
  have tb : ∀ p : Nat.Primes, (((p : ℕ) : ℂ) ^ (-(β + t * Complex.I))).re = boltzmann β p * Real.cos (freq p * t) := fun p => by
    have p0 : (0 : ℝ) < p := by exact_mod_cast p.2.pos
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast p.2.ne_zero), ← Complex.natCast_log, Complex.exp_re, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, boltzmann, Real.rpow_def_of_pos p0]
    have i : (-((β : ℂ) + t * Complex.I)).im = -t := by simp
    have j : (-((β : ℂ) + t * Complex.I)).re = -β := by simp
    rw [i, j, mul_neg _ t, Real.cos_neg]
  simp only [ta] at a
  simp only [tb] at b
  have sm : Summable fun p => boltzmann β p * Real.cos (freq p * t) := .of_norm_bounded (summable_boltzmann h) fun p => by
    rw [norm_mul, Real.norm_of_nonneg (boltzmann_pos β p).le]
    exact mul_le_of_le_one_right (boltzmann_pos β p).le (Real.abs_cos_le_one _)
  have e : decay (boltzmann β) t = ∑' p, boltzmann β p - ∑' p, boltzmann β p * Real.cos (freq p * t) := by
    rw [← (summable_boltzmann h).tsum_sub sm]
    exact tsum_congr fun p => by ring
  show Real.log ‖riemannZeta β‖ + -Real.log ‖riemannZeta (β + t * Complex.I)‖ + -(2 * K) ≤ decay (boltzmann β) t
  rw [e]
  linarith [a.2, b.1]

end

end DimensionalUnification.SharedModes

#print axioms DimensionalUnification.SharedModes.coupled_evolution
#print axioms DimensionalUnification.SharedModes.tendsto_sum
#print axioms DimensionalUnification.SharedModes.tendsto_area
#print axioms DimensionalUnification.SharedModes.visibility_prod
#print axioms DimensionalUnification.SharedModes.decay_pos
#print axioms DimensionalUnification.SharedModes.decay_recurs
#print axioms DimensionalUnification.SharedModes.clean_iff
#print axioms DimensionalUnification.SharedModes.clean_phase
#print axioms DimensionalUnification.SharedModes.fold_is_clean
#print axioms DimensionalUnification.SharedModes.fold_decoheres
