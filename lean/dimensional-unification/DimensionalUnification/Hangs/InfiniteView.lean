import DimensionalUnification.Hangs.Cut

/-!
# The first law for a view with infinitely many levels

`Cut` reads a horizon as a cut of a wave, with a view of one side that has finitely many levels. A field has infinitely many, and so has the whole of
the prime modes, which has a temperature of its own only for that reason (`Temperature.finite_part_any_heat`). Here the view has a level for every
whole number. Everything that `Cut` needs of it still holds.

A state of the view is given by its eigenvectors, any orthonormal basis `v`, and its eigenvalues `r`. So the levels of the vacuum may interfere. The
vacuum has the Boltzmann weights `q` in its own basis `e`. `overlap` is `‖⟪v i, e j⟫‖²`.
* `entropy_eq`: **the first law, exactly.** For a state of finite energy and entropy, the entropy is the energy over the temperature, plus the
  logarithm of the partition function, less a shortfall. `short_nonneg`: the shortfall is never negative. So no state at that energy has more entropy
  than the first two terms give.
* `Change.first_law`: **if the entropy has a slope at the vacuum, it is that of the energy over the temperature.** The shortfall is least there, and
  a least value has no slope. Nothing else is asked of the change.
* `exists_change`: there is such a change for every energy, with the levels `log n` of the whole.
* `Spacetime.einstein_iff_infinite`: at every horizon let the vacuum leave the least room under the cap `η × area`, for a view with infinitely many
  levels. That is possible at all of them **exactly when** Einstein's equation holds.

**What is taken.** All that `Cut` takes, but for the number of levels. That the thermal state exists, so the partition function converges. That the
state of a view has eigenvectors that make a basis. That its entropy has a slope at the vacuum, which `Cut` derives from a smooth wave. **Not
shown.** The case of a field right up to its horizon. There the partition function diverges, as it does for the whole at its own temperature, and
there is only the approach.
-/

namespace DimensionalUnification.InfiniteView

open Filter Topology
open DimensionalUnification.S0 DimensionalUnification.S1 DimensionalUnification.S3
open scoped InnerProductSpace

noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- How much the eigenvector `v i` has of the level `e j`. -/
def overlap (v e : HilbertBasis ℕ ℂ K) (x : ℕ × ℕ) : ℝ := ‖⟪v x.1, e x.2⟫_ℂ‖ ^ 2

variable {v e : HilbertBasis ℕ ℂ K} {r E : ℕ → ℝ} {β : ℝ}

theorem overlap_nonneg (v e : HilbertBasis ℕ ℂ K) (x : ℕ × ℕ) : 0 ≤ overlap v e x := sq_nonneg _

theorem hasSum_sq (e : HilbertBasis ℕ ℂ K) (y : K) : HasSum (fun j => ‖⟪e j, y⟫_ℂ‖ ^ 2) (‖y‖ ^ 2) := by
  have := (e.hasSum_inner_mul_inner y y).mapL Complex.reCLM
  rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K] at this
  convert this using 1
  · funext j
    rw [Complex.reCLM_apply, ← inner_conj_symm y (e j), Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  · norm_cast

theorem overlap_right (v e : HilbertBasis ℕ ℂ K) (i : ℕ) : HasSum (fun j => overlap v e (i, j)) 1 := by
  have := hasSum_sq e (v i)
  rw [v.orthonormal.1 i, one_pow] at this
  exact this.congr_fun fun j => by rw [overlap, norm_inner_symm]

theorem overlap_left (v e : HilbertBasis ℕ ℂ K) (j : ℕ) : HasSum (fun i => overlap v e (i, j)) 1 := by
  have := hasSum_sq v (e j)
  rwa [e.orthonormal.1 j, one_pow] at this

theorem overlap_symm (v e : HilbertBasis ℕ ℂ K) (i j : ℕ) : overlap v e (i, j) = overlap e v (j, i) := by rw [overlap, overlap, norm_inner_symm]

theorem overlap_self (e : HilbertBasis ℕ ℂ K) (i j : ℕ) : overlap e e (i, j) = if i = j then 1 else 0 := by
  rw [overlap, orthonormal_iff_ite.mp e.orthonormal]
  split_ifs <;> simp

attribute [local irreducible] overlap

/-- A weight on the eigenvectors, spread over the levels. -/
theorem hasSum_left (v e : HilbertBasis ℕ ℂ K) {f : ℕ → ℝ} {a : ℝ} (f0 : ∀ i, 0 ≤ f i) (hf : HasSum f a) :
    HasSum (fun x : ℕ × ℕ => overlap v e x * f x.1) a := by
  have row : ∀ i, HasSum (fun j => overlap v e (i, j) * f i) (f i) := fun i => by simpa only [one_mul] using (overlap_right v e i).mul_right (f i)
  have s : Summable fun x : ℕ × ℕ => overlap v e x * f x.1 := by
    refine (summable_prod_of_nonneg fun x => mul_nonneg (overlap_nonneg v e x) (f0 _)).2 ⟨fun i => (row i).summable, ?_⟩
    exact hf.summable.congr fun i => (row i).tsum_eq.symm
  have h : HasSum f (∑' x : ℕ × ℕ, overlap v e x * f x.1) := by
    exact s.hasSum.prod_fiberwise row
  have t := s.hasSum
  rwa [h.unique hf] at t

theorem hasSum_right (v e : HilbertBasis ℕ ℂ K) {f : ℕ → ℝ} (f0 : ∀ i, 0 ≤ f i) (hf : HasSum f 1) :
    HasSum (fun x : ℕ × ℕ => overlap v e x * f x.2) 1 := by
  have h := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 (hasSum_left e v f0 hf)
  exact h.congr_fun fun x => by rw [show x = (x.1, x.2) from rfl, overlap_symm]; rfl

/-- The partition function. -/
def partition (E : ℕ → ℝ) (β : ℝ) : ℝ := ∑' n, Real.exp (-(β * E n))

/-- The Boltzmann weights of the vacuum. -/
def boltz (E : ℕ → ℝ) (β : ℝ) (n : ℕ) : ℝ := Real.exp (-(β * E n)) / partition E β

theorem partition_pos (h : Summable fun n => Real.exp (-(β * E n))) : 0 < partition E β :=
  h.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

theorem boltz_pos (h : Summable fun n => Real.exp (-(β * E n))) (n : ℕ) : 0 < boltz E β n := div_pos (Real.exp_pos _) (partition_pos h)

theorem hasSum_boltz (h : Summable fun n => Real.exp (-(β * E n))) : HasSum (boltz E β) 1 := by
  have := h.hasSum.div_const (partition E β)
  rwa [show ∑' n, Real.exp (-(β * E n)) = partition E β from rfl, div_self (partition_pos h).ne'] at this

theorem log_boltz (h : Summable fun n => Real.exp (-(β * E n))) (n : ℕ) : Real.log (boltz E β n) = -(β * E n) - Real.log (partition E β) := by
  rw [boltz, Real.log_div (Real.exp_pos _).ne' (partition_pos h).ne', Real.log_exp]

/-- The energy of the state. -/
def energy (v e : HilbertBasis ℕ ℂ K) (r E : ℕ → ℝ) : ℝ := ∑' x : ℕ × ℕ, overlap v e x * r x.1 * E x.2

/-- The entropy of the state: von Neumann's, from the eigenvalues. -/
def entropy (r : ℕ → ℝ) : ℝ := ∑' i, Real.negMulLog (r i)

/-- One term of the shortfall. -/
def miss (v e : HilbertBasis ℕ ℂ K) (r q : ℕ → ℝ) (x : ℕ × ℕ) : ℝ :=
  overlap v e x * (r x.1 * (Real.log (r x.1) - Real.log (q x.2)) - r x.1 + q x.2)

/-- What the entropy falls short of: the relative entropy to the vacuum. -/
def short (v e : HilbertBasis ℕ ℂ K) (r q : ℕ → ℝ) : ℝ := ∑' x, miss v e r q x

theorem gap_nonneg {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) : 0 ≤ a * (Real.log a - Real.log q) - a + q := by
  rcases ha.eq_or_lt with rfl | h
  · simpa using hq.le
  · have := Real.log_le_sub_one_of_pos (div_pos hq h)
    rw [Real.log_div hq.ne' h.ne'] at this
    have := mul_le_mul_of_nonneg_left this h.le
    rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ h.ne'] at this
    rw [mul_sub]
    linarith

section state

variable (hZ : Summable fun n => Real.exp (-(β * E n))) (r0 : ∀ i, 0 ≤ r i)
include hZ r0

theorem miss_nonneg (x : ℕ × ℕ) : 0 ≤ miss v e r (boltz E β) x := mul_nonneg (overlap_nonneg v e x) (gap_nonneg (r0 _) (boltz_pos hZ _))

/-- **THEOREM** (the shortfall is never negative). -/
theorem short_nonneg : 0 ≤ short v e r (boltz E β) := tsum_nonneg (miss_nonneg hZ r0)

/-- **THEOREM** (the first law, exactly). -/
theorem entropy_eq (r1 : HasSum r 1) (fin : Summable fun x : ℕ × ℕ => overlap v e x * r x.1 * E x.2)
    (ent : Summable fun i => Real.negMulLog (r i)) :
    entropy r = β * energy v e r E + Real.log (partition E β) - short v e r (boltz E β) := by
  have a := hasSum_left v e r0 r1
  have b := hasSum_right v e (fun n => (boltz_pos hZ n).le) (hasSum_boltz hZ)
  have t := hasSum_left v e (fun i => Real.negMulLog_nonneg (r0 i) (le_hasSum r1 i fun j _ => r0 j)) ent.hasSum
  have s := (((fin.hasSum.mul_left β).add (a.mul_right (Real.log (partition E β)))).sub t).sub (a.sub b)
  have m : short v e r (boltz E β) = β * energy v e r E + 1 * Real.log (partition E β) - entropy r - (1 - 1) :=
    (s.congr_fun fun x => by rw [miss, log_boltz hZ, Real.negMulLog]; ring).tsum_eq
  rw [m]
  ring

omit hZ r0 in
/-- The vacuum has none. -/
theorem short_boltz : short e e (boltz E β) (boltz E β) = 0 := by
  refine (tsum_congr fun x => ?_).trans tsum_zero
  rw [miss, show x = (x.1, x.2) from rfl, overlap_self]
  split_ifs with h
  · dsimp only at h ⊢; rw [h]; ring
  · rw [zero_mul]

end state

/-! ## A small change -/

/-- **A change of the view**, by an amount `x` in either direction, for a view with infinitely many levels. At `x = 0` it is in its thermal state at
the temperature of `b`. -/
structure Change (b : ThermalBath) where
  /-- The states of the view. -/
  K : Type
  [normed : NormedAddCommGroup K]
  [inner : InnerProductSpace ℂ K]
  /-- The levels, and their energies. -/
  level : HilbertBasis ℕ ℂ K
  E : ℕ → ℝ
  finite : Summable fun n => Real.exp (-(1 / b.kT * E n))
  /-- The eigenvectors and eigenvalues at `x`. -/
  vector : ℝ → HilbertBasis ℕ ℂ K
  value : ℝ → ℕ → ℝ
  nonneg : ∀ x i, 0 ≤ value x i
  one : ∀ x, HasSum (value x) 1
  finite_energy : ∀ x, Summable fun y : ℕ × ℕ => overlap (vector x) level y * value x y.1 * E y.2
  finite_entropy : ∀ x, Summable fun i => Real.negMulLog (value x i)
  vacuum : vector 0 = level ∧ value 0 = boltz E (1 / b.kT)
  slope : DifferentiableAt ℝ (fun x => InfiniteView.entropy (value x)) 0

attribute [instance] Change.normed Change.inner

namespace Change

variable {b : ThermalBath} (X : Change b)

def energy (x : ℝ) : ℝ := InfiniteView.energy (X.vector x) X.level (X.value x) X.E

def entropy (x : ℝ) : ℝ := InfiniteView.entropy (X.value x)

def short (x : ℝ) : ℝ := InfiniteView.short (X.vector x) X.level (X.value x) (boltz X.E (1 / b.kT))

theorem entropy_eq (x : ℝ) : X.entropy x = X.energy x / b.kT + Real.log (partition X.E (1 / b.kT)) - X.short x := by
  rw [entropy, InfiniteView.entropy_eq (v := X.vector x) (e := X.level) X.finite (X.nonneg x) (X.one x) (X.finite_energy x) (X.finite_entropy x),
    energy, short]
  ring

theorem short_nonneg (x : ℝ) : 0 ≤ X.short x := InfiniteView.short_nonneg X.finite (X.nonneg x)

theorem short_zero : X.short 0 = 0 := by rw [short, X.vacuum.1, X.vacuum.2]; exact short_boltz

/-- **THEOREM** (the first law, to first order). -/
theorem first_law {Q : ℝ} (hQ : HasDerivAt X.energy Q 0) : HasDerivAt X.entropy (Q / b.kT) 0 := by
  have hS : HasDerivAt X.entropy (deriv X.entropy 0) 0 := X.slope.hasDerivAt
  have h := ((hQ.div_const b.kT).add_const (Real.log (partition X.E (1 / b.kT)))).sub hS
  have least : IsLocalMin (fun x => X.energy x / b.kT + Real.log (partition X.E (1 / b.kT)) - X.entropy x) 0 := .of_forall fun x => by
    simp only [X.entropy_eq, sub_sub_cancel]
    exact X.short_zero.trans_le (X.short_nonneg x)
  have z := least.hasDerivAt_eq_zero h
  rwa [← sub_eq_zero.1 z] at hS

end Change

/-! ## The levels of the whole -/

/-- With the eigenvectors of the vacuum, only the diagonal counts. -/
theorem hasSum_diag (e : HilbertBasis ℕ ℂ K) {F : ℕ × ℕ → ℝ} {a : ℝ} (h : HasSum (fun n => F (n, n)) a) :
    HasSum (fun x => overlap e e x * F x) a := by
  have inj : Function.Injective fun n : ℕ => (n, n) := fun m n h => (Prod.ext_iff.1 h).1
  refine (inj.hasSum_iff fun x hx => ?_).1 (h.congr_fun fun n => ?_)
  · rw [show x = (x.1, x.2) from rfl, overlap_self, ite_eq_right fun e => hx ⟨x.1, Prod.ext rfl e⟩, zero_mul]
  · rw [Function.comp, overlap_self, ite_eq_left rfl, one_mul]

/-- What goes from the lowest level to the next. -/
def shift (n : ℕ) : ℝ := if n = 0 then -1 else if n = 1 then 1 else 0

theorem hasSum_shift (f : ℕ → ℝ) : HasSum (fun n => shift n * f n) (f 1 - f 0) := by
  have : HasSum (fun n => shift n * f n) (∑ n ∈ Finset.range 2, shift n * f n) := hasSum_sum_of_ne_finset_zero fun n hn => by
    have : ¬n < 2 := fun h => hn (Finset.mem_range.2 h)
    rw [shift, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
  convert this using 1
  simp [Finset.sum_range_succ, shift]
  ring

/-- Only two terms of the entropy change. -/
theorem hasSum_shifted {q : ℕ → ℝ} (ent : Summable fun n => Real.negMulLog (q n)) (a : ℝ) :
    HasSum (fun n => Real.negMulLog (q n + a * shift n)) (∑' n, Real.negMulLog (q n) +
      ((Real.negMulLog (q 0 + a * shift 0) - Real.negMulLog (q 0)) + (Real.negMulLog (q 1 + a * shift 1) - Real.negMulLog (q 1)))) := by
  have h : HasSum (fun n => Real.negMulLog (q n + a * shift n) - Real.negMulLog (q n))
      (∑ n ∈ Finset.range 2, (Real.negMulLog (q n + a * shift n) - Real.negMulLog (q n))) := hasSum_sum_of_ne_finset_zero fun n hn => by
    have : ¬n < 2 := fun h => hn (Finset.mem_range.2 h)
    rw [shift, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, add_zero, sub_self]
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  exact (ent.hasSum.add h).congr_fun fun n => by ring

theorem differentiable_shifted {q : ℕ → ℝ} (q0 : ∀ n, 0 < q n) (ent : Summable fun n => Real.negMulLog (q n)) {s : ℝ → ℝ}
    (hs : DifferentiableAt ℝ s 0) (s0 : s 0 = 0) : DifferentiableAt ℝ (fun x => InfiniteView.entropy fun n => q n + s x * shift n) 0 := by
  have D : ∀ n, DifferentiableAt ℝ (fun x => Real.negMulLog (q n + s x * shift n) - Real.negMulLog (q n)) 0 := fun n => by
    have k : DifferentiableAt ℝ (fun x => q n + s x * shift n) 0 := (hs.mul_const _).const_add _
    have k0 : q n + s 0 * shift n ≠ 0 := by rw [s0, zero_mul, add_zero]; exact (q0 n).ne'
    exact (DifferentiableAt.comp (0 : ℝ) (Real.differentiableAt_negMulLog k0) k).sub_const _
  have e : (fun x => InfiniteView.entropy fun n => q n + s x * shift n) = fun x => ∑' n, Real.negMulLog (q n) +
      ((Real.negMulLog (q 0 + s x * shift 0) - Real.negMulLog (q 0)) + (Real.negMulLog (q 1 + s x * shift 1) - Real.negMulLog (q 1))) :=
    funext fun x => (hasSum_shifted ent (s x)).tsum_eq
  rw [e]
  exact ((D 0).fun_add (D 1)).const_add _

/-- The levels `log n` of the whole, at the inverse temperature `2` in its own unit. -/
def wholeLevel (b : ThermalBath) (n : ℕ) : ℝ := b.kT * (2 * Real.log (n + 1))

theorem exp_wholeLevel (b : ThermalBath) (n : ℕ) : Real.exp (-(1 / b.kT * wholeLevel b n)) = 1 / ((n : ℝ) + 1) ^ 2 := by
  have p : (0 : ℝ) < n + 1 := by positivity
  rw [wholeLevel, ← mul_assoc, one_div_mul_cancel b.hkT.ne', one_mul, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log p, one_div, sq]

theorem summable_whole (b : ThermalBath) : Summable fun n => Real.exp (-(1 / b.kT * wholeLevel b n)) := by
  simp only [exp_wholeLevel]
  exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)

theorem summable_whole_energy (b : ThermalBath) : Summable fun n => boltz (wholeLevel b) (1 / b.kT) n * wholeLevel b n := by
  have s : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := by
    exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by norm_num : (1 : ℝ) < 3 / 2))
  have Z := partition_pos (summable_whole b)
  refine .of_nonneg_of_le (fun n => ?_) (fun n => ?_) (s.mul_left (4 * b.kT / partition (wholeLevel b) (1 / b.kT)))
  · exact mul_nonneg (boltz_pos (summable_whole b) n).le (mul_nonneg b.hkT.le (mul_nonneg two_pos.le (Real.log_nonneg (by simp))))
  · have p : (0 : ℝ) < n + 1 := by positivity
    have l := Real.log_le_rpow_div p.le (show (0 : ℝ) < 1 / 2 by norm_num)
    have e : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 2 = 1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub p, one_div (((n : ℝ) + 1) ^ (3 / 2 : ℝ)), ← Real.rpow_neg p.le]
      congr 1; norm_num
    rw [boltz, exp_wholeLevel, wholeLevel, ← e]
    have := b.hkT
    calc 1 / ((n : ℝ) + 1) ^ 2 / partition (wholeLevel b) (1 / b.kT) * (b.kT * (2 * Real.log (n + 1)))
        = b.kT * 2 / (((n : ℝ) + 1) ^ 2 * partition (wholeLevel b) (1 / b.kT)) * Real.log (n + 1) := by field_simp
      _ ≤ b.kT * 2 / (((n : ℝ) + 1) ^ 2 * partition (wholeLevel b) (1 / b.kT)) * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) / (1 / 2)) := by gcongr
      _ = _ := by field_simp; ring

/-- **THEOREM** (every energy can be had), by a change of the thermal state of the whole's own levels. -/
theorem exists_change (b : ThermalBath) (Q : ℝ) : ∃ X : Change b, HasDerivAt X.energy Q 0 := by
  let e : HilbertBasis ℕ ℂ Cut.Change.Unseen := Cut.Change.direction
  let E := wholeLevel b
  let q := boltz E (1 / b.kT)
  have hZ := summable_whole b
  have q0 : ∀ n, 0 < q n := boltz_pos hZ
  let m := min (q 0) (q 1)
  have m0 : 0 < m := lt_min (q0 0) (q0 1)
  have gap : 0 < E 1 - E 0 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have := b.hkT
    simp only [E, wholeLevel]
    norm_num
    positivity
  let c := Q / (m * (E 1 - E 0))
  let s : ℝ → ℝ := fun x => m * Real.sin (c * x)
  have sm : ∀ x, |s x| ≤ m := fun x => by
    rw [abs_mul, abs_of_pos m0]; exact mul_le_of_le_one_right m0.le (Real.abs_sin_le_one _)
  have hs : HasDerivAt s (m * c) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul c).sin).const_mul m
    simpa using this
  let r : ℝ → ℕ → ℝ := fun x n => q n + s x * shift n
  have en : ∀ x, HasSum (fun y : ℕ × ℕ => overlap e e y * r x y.1 * E y.2) (∑' n, q n * E n + s x * (E 1 - E 0)) := fun x => by
    have := hasSum_diag e (F := fun y => r x y.1 * E y.2) (((summable_whole_energy b).hasSum.add ((hasSum_shift E).mul_left (s x))).congr_fun
      fun n => by simp only [r, q, E]; ring)
    exact this.congr_fun fun y => by ring
  have ent : Summable fun n => Real.negMulLog (q n) :=
    (((summable_whole_energy b).div_const b.kT).add ((hasSum_boltz hZ).summable.mul_right (Real.log (partition E (1 / b.kT))))).congr
      fun n => by simp only [q, Real.negMulLog]; rw [log_boltz hZ]; ring
  have s0 : s 0 = 0 := by simp [s]
  refine ⟨{ K := Cut.Change.Unseen, level := e, E := E, finite := hZ, vector := fun _ => e, value := r,
            nonneg := fun x i => ?_, one := fun x => ?_, finite_energy := fun x => (en x).summable,
            finite_entropy := fun x => (hasSum_shifted ent (s x)).summable,
            vacuum := ⟨rfl, ?_⟩, slope := ?_ }, ?_⟩
  · have := abs_le.1 (sm x)
    simp only [r, shift]
    split_ifs with h h'
    · subst h; linarith [min_le_left (q 0) (q 1)]
    · subst h'; linarith [min_le_right (q 0) (q 1)]
    · linarith [q0 i]
  · have := (hasSum_boltz hZ).add ((hasSum_shift fun _ => 1).mul_left (s x))
    rw [sub_self, mul_zero, add_zero] at this
    exact this.congr_fun fun n => by simp only [r, q]; ring
  · funext n; simp only [r, s0]; ring
  · exact differentiable_shifted q0 ent hs.differentiableAt s0
  · show HasDerivAt (fun x => InfiniteView.energy e e (r x) E) Q 0
    have h := (hs.mul_const (E 1 - E 0)).const_add (∑' n, q n * E n)
    have k : m * c * (E 1 - E 0) = Q := by simp only [c]; field_simp
    rw [k] at h
    exact h.congr_of_eventuallyEq (.of_forall fun x => (en x).tsum_eq)

/-- **The vacuum leaves the least room**, for a view with infinitely many levels: as `Cut.Holds`. -/
def Holds (b : ThermalBath) (Q A : ℝ) : Prop :=
  ∃ (X : Change b) (cap : ℝ → ℝ), HasDerivAt X.energy Q 0 ∧ HasDerivAt cap A 0 ∧ (∀ᶠ x in 𝓝 0, X.entropy x ≤ cap x) ∧
    ∀ᶠ x in 𝓝 0, cap 0 - X.entropy 0 ≤ cap x - X.entropy x

/-- **THEOREM** (it says as much as an equation). -/
theorem holds_iff {b : ThermalBath} {Q A : ℝ} : Holds b Q A ↔ Q = b.kT * A := by
  refine ⟨fun ⟨X, _, hQ, hA, _, least⟩ => Cut.balance b.hkT (X.first_law hQ) hA least, fun h => ?_⟩
  obtain ⟨X, hX⟩ := exists_change b Q
  have hA := (hX.div_const b.kT).add_const (Real.log (partition X.E (1 / b.kT)))
  rw [h, mul_div_cancel_left₀ _ b.hkT.ne'] at hA
  refine ⟨X, _, hX, hA, .of_forall fun x => ?_, .of_forall fun x => ?_⟩
  · rw [X.entropy_eq]; linarith [X.short_nonneg x]
  · rw [X.entropy_eq, X.entropy_eq, X.short_zero]; linarith [X.short_nonneg x]

end

end DimensionalUnification.InfiniteView

namespace DimensionalUnification.Geometry.Spacetime

open DimensionalUnification.S6 DimensionalUnification.Chain

variable {d : ℕ} (S : Spacetime d) (K : Scales d)

/-- **THEOREM** (Einstein's equation, from views with infinitely many levels). -/
theorem einstein_iff_infinite (hd : 3 ≤ d) :
    (∀ p k, IsNull k → InfiniteView.Holds (S.bath K p) (S.heatAcross K p k) (S.areaEntropy K p k)) ↔
      ∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b = C (8 * Real.pi * newtonG K.ħ K.η) * S.T a b := by
  simp only [InfiniteView.holds_iff, ← Cut.holds_iff]
  exact S.einstein_iff_cut K hd

end DimensionalUnification.Geometry.Spacetime

#print axioms DimensionalUnification.InfiniteView.entropy_eq
#print axioms DimensionalUnification.InfiniteView.Change.first_law
#print axioms DimensionalUnification.InfiniteView.exists_change
#print axioms DimensionalUnification.InfiniteView.holds_iff
#print axioms DimensionalUnification.Geometry.Spacetime.einstein_iff_infinite
