import Mathlib

/-! Sharp two-probe bound for the real Gaussian kernel.
Physical normalisations and field assumptions are in CLOCK_LOCAL.md. -/
namespace ClockLocal
noncomputable section
open Real MeasureTheory Filter Topology

def rate (a : ℝ) := √(1+a^2)-a

theorem rate_pos (a : ℝ) : 0 < rate a := by
  unfold rate
  have hs := Real.sq_sqrt (show 0 ≤ 1+a^2 by positivity)
  have hn := Real.sqrt_nonneg (1+a^2)
  nlinarith

theorem rate_eq (a : ℝ) : (rate a)^2+2*a*rate a = 1 := by
  unfold rate
  nlinarith [Real.sq_sqrt (show 0 ≤ 1+a^2 by positivity)]

theorem rate_lt {a : ℝ} (ha : 0 < a) : rate a < 1 := by
  nlinarith [rate_eq a, mul_pos ha (rate_pos a)]

theorem rate_decreases {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) : rate b ≤ rate a := by
  by_contra! h
  have ht := rate_pos a
  nlinarith [rate_eq a, rate_eq b, mul_le_mul_of_nonneg_right hb ht.le]

def kernel (a x y : ℝ) :=
  exp (-a*(x^2+y^2)/2-(x-y)^2/(4*a)) / √(4*π*a)

def ground (a x : ℝ) := exp (-(a+rate a)*x^2/2)

def jump (a x y : ℝ) :=
  exp (-(1/(4*a*(rate a)^2))*(y-(rate a)^2*x)^2) / √(4*π*a)

theorem symmetry (a x y : ℝ) : kernel a x y = kernel a y x := by
  unfold kernel
  rw [add_comm (x^2), ← neg_sub y x, neg_sq]

theorem conjugate {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    kernel a x y * ground a y = jump a x y * ground a x := by
  have ht := rate_pos a
  unfold kernel ground jump
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← exp_add, ← exp_add]
  congr 2
  field_simp
  have h : (x^2*rate a^2-y^2*(2*a*rate a+1))*(rate a^2+2*a*rate a-1) = 0 :=
    mul_eq_zero_of_right _ (sub_eq_zero.mpr (rate_eq a))
  linarith only [h]

theorem jump_mass {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∫ y : ℝ, jump a x y) = rate a := by
  have ht := rate_pos a
  let k := 1/(4*a*(rate a)^2)
  unfold jump
  rw [integral_div, integral_sub_right_eq_self (fun z : ℝ => exp (-k*z^2)),
    integral_gaussian]
  have h : π / k = (rate a)^2*(4*π*a) := by
    unfold k
    field_simp
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.le,
    mul_div_cancel_right₀ _ (by positivity)]

theorem row_integrable {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Integrable (fun y => jump a x y) := by
  have ht := rate_pos a
  exact ((integrable_exp_neg_mul_sq (show 0 < 1/(4*a*(rate a)^2) by positivity)).comp_sub_right
    (rate a^2*x)).div_const _

theorem ground_row {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∫ y : ℝ, kernel a x y * ground a y) = rate a * ground a x := by
  simp_rw [conjugate ha]
  rw [integral_mul_const, jump_mass ha]

theorem schur {a : ℝ} (ha : 0 < a) (x y u v : ℝ) :
    kernel a x y * u * v ≤ (u^2*jump a x y+v^2*jump a y x)/2 := by
  have hx : 0 < ground a x := by unfold ground; positivity
  have hy : 0 < ground a y := by unfold ground; positivity
  have hk : 0 ≤ kernel a x y := by unfold kernel; positivity
  have h1 := conjugate ha x y
  have h2 := conjugate ha y x
  rw [symmetry a y x] at h2
  apply le_of_mul_le_mul_right _ (mul_pos hx hy)
  linarith only [mul_nonneg hk (sq_nonneg (u*ground a y-v*ground a x)),
    congrArg (fun m => u^2 * m * ground a y) h1,
    congrArg (fun m => v^2 * m * ground a x) h2]

def row (a : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) := (f p.1)^2 * jump a p.1 p.2

theorem row_int {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hm : Measurable f)
    (hf : Integrable (fun x => (f x)^2)) :
    Integrable (row a f) (volume.prod volume) := by
  have hm' : Measurable (row a f) := by unfold row jump; fun_prop
  rw [integrable_prod_iff hm'.aestronglyMeasurable]
  constructor
  · exact Eventually.of_forall (fun x => (row_integrable ha x).const_mul ((f x)^2))
  · have hn (x y : ℝ) : ‖row a f (x,y)‖ = (f x)^2*jump a x y := by
      rw [Real.norm_eq_abs]
      exact abs_of_nonneg (by unfold row jump; positivity)
    simp_rw [hn, integral_const_mul, jump_mass ha]
    exact hf.mul_const _

theorem kernel_bound {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hm : Measurable f)
    (hf : Integrable (fun x => (f x)^2)) :
    (∫ p : ℝ × ℝ, kernel a p.1 p.2 * |f p.1| * |f p.2| ∂volume.prod volume)
    ≤ rate a * (∫ x : ℝ, (f x)^2) := by
  have hi := row_int ha hm hf
  have hs : Integrable (fun p => row a f p.swap) (volume.prod volume) := hi.swap
  have hr : (∫ p, row a f p ∂volume.prod volume) = rate a * (∫ x : ℝ, (f x)^2) := by
    rw [integral_prod _ hi]
    simp only [row, integral_const_mul, jump_mass ha, integral_mul_const]
    ring
  calc
    _ ≤ ∫ p, (row a f p + row a f p.swap)/2 ∂volume.prod volume := by
      refine integral_mono_of_nonneg ?_ ((hi.add hs).div_const 2) ?_
      · exact Eventually.of_forall fun p => by
          change 0 ≤ kernel a p.1 p.2 * |f p.1| * |f p.2|
          unfold kernel
          positivity
      · exact Eventually.of_forall fun p => by
          simpa only [row, Prod.fst_swap, Prod.snd_swap, sq_abs] using
            schur ha p.1 p.2 |f p.1| |f p.2|
    _ = _ := by
      rw [integral_div, integral_add hi hs, integral_prod_swap, hr]
      ring

theorem ground_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => (ground a x)^2) := by
  have hp := rate_pos a
  have he (x : ℝ) : (ground a x)^2 = exp (-(a+rate a)*x^2) := by
    unfold ground
    rw [sq, ← exp_add]
    ring_nf
  simp_rw [he]
  exact integrable_exp_neg_mul_sq (by positivity)

theorem attained {a : ℝ} (ha : 0 < a) :
    (∫ p : ℝ × ℝ, kernel a p.1 p.2 * ground a p.1 * ground a p.2 ∂volume.prod volume)
      = rate a * (∫ x : ℝ, (ground a x)^2) := by
  have hi := row_int ha (f := ground a) (by unfold ground; fun_prop) (ground_integrable ha)
  have he (p : ℝ × ℝ) : kernel a p.1 p.2 * ground a p.1 * ground a p.2 =
      row a (ground a) p := by
    unfold row
    rw [mul_right_comm, conjugate ha]
    ring
  simp_rw [he]
  rw [integral_prod _ hi]
  simp only [row, integral_const_mul, jump_mass ha, integral_mul_const]
  ring

/-- Integral over the radial displacement z inside the second ball.
The remaining factors of the cap average are constant. -/
theorem cap_moment (b r : ℝ) :
    (∫ z in -b..b, (b^2-z^2)*(r^2-z^2)) = 4*b^3*(r^2-b^2/5)/3 := by
  let F := fun z : ℝ => b^2*r^2*z-((b^2+r^2)/3)*z^3+(1/5)*z^5
  have hf (z : ℝ) : HasDerivAt F ((b^2-z^2)*(r^2-z^2)) z := by
    have h := hasDerivAt_id' z
    convert (((h.const_mul (b^2*r^2)).sub
      ((h.pow 3).const_mul ((b^2+r^2)/3))).add ((h.pow 5).const_mul (1/5))) using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hf z)
    ((by fun_prop : Continuous (fun z => (b^2-z^2)*(r^2-z^2))).intervalIntegrable _ _)]
  unfold F
  ring

/-- q = exp(-1), r = 1/32. The tail estimate is an input. -/
def signal (q : ℝ) := 6*q*(1-q^2/5)/(π*(1-q))
def tail (q : ℝ) := cosh (1/q-1)/(8*π*q)

theorem range_q : 4/11 ≤ exp (-1) ∧ exp (-1) ≤ 1/2 := by
  rw [exp_neg, inv_eq_one_div, le_div_iff₀ (exp_pos _), div_le_iff₀ (exp_pos _)]
  constructor <;> linarith [exp_one_lt_d9, add_one_le_exp 1]

theorem cosh_bound {q : ℝ} (lo : 4/11 ≤ q) (hi : q ≤ 1/2) :
    cosh (1/q-1) ≤ 35/8 := by
  have hq : 0 < q := by linarith
  have hl : 1 ≤ 1/q := (le_div_iff₀ hq).mpr (by linarith)
  have hu : 1/q ≤ 11/4 := (div_le_iff₀ hq).mpr (by linarith)
  have he : exp 1 ≤ 11/4 := by linarith [exp_one_lt_d9]
  have he2 : exp 2 ≤ (11/4)^2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add, ← sq]
    exact pow_le_pow_left₀ (exp_pos _).le he 2
  apply le_trans (b := cosh 2)
  · rw [cosh_le_cosh, abs_of_nonneg (by linarith : 0 ≤ 1/q-1), abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  rw [cosh_eq]
  linarith [exp_le_one_iff.mpr (show (-2:ℝ) ≤ 0 by norm_num)]

theorem gap {q : ℝ} (lo : 4/11 ≤ q) (hi : q ≤ 1/2) :
    1/2 < signal q - tail q := by
  have hq : 0 < q := by linarith
  have h1 : 0 < 1-q := by linarith
  have hs : (114/35)/π ≤ signal q := by
    unfold signal
    rw [div_le_div_iff₀ pi_pos (by positivity)]
    have hu : 19/20 ≤ 1-q^2/5 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hu (mul_pos pi_pos hq).le,
      mul_le_mul_of_nonneg_left lo pi_pos.le]
  have ht : tail q ≤ (385/256)/π := by
    unfold tail
    rw [div_le_div_iff₀ (by positivity) pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left (cosh_bound lo hi) pi_pos.le,
      mul_le_mul_of_nonneg_left lo pi_pos.le]
  have h : (1:ℝ)/2 < (114/35)/π-(385/256)/π := by
    rw [← sub_div, lt_div_iff₀ pi_pos]
    linarith [pi_lt_d2]
  linarith

theorem local_commutator {c : ℝ} (h : |c-signal (exp (-1))| ≤ tail (exp (-1))) :
    1/2 < c := by
  linarith [(abs_le.mp h).1, gap range_q.1 range_q.2]

theorem cross_separation {q : ℝ} (lo : 4/11 ≤ q) :
    let T := 1-q
    T + 1/32 < 1 ∧ 3-T-(1+q)/32 > T := by
  dsimp
  constructor <;> linarith

theorem packing {m R : ℝ} (hR : 0 < R) (cover : 4*π ≤ m*(π*(3/R)^2)) :
    4*R^2/9 ≤ m := by
  field_simp at cover
  linarith

theorem rate_bound (a : ℝ) : rate a ≤ exp (-(a-a^2/2)) := by
  have h : √(1+a^2) ≤ 1+a^2/2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_nonneg (a^2)]
  unfold rate
  linarith [Real.add_one_le_exp (-(a-a^2/2))]

theorem block_bound {m : ℕ} {u a c P : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hc : u ≤ c) (pack : 4*a^2/9 ≤ (m:ℝ)) (bound : P ≤ rate c ^ m) :
    P ≤ exp (-((4*a^2/9)*(u-u^2/2))) := by
  have h := (rate_decreases hu hc).trans (rate_bound u)
  apply (bound.trans (pow_le_pow_left₀ (rate_pos c).le h m)).trans
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hp : 0 ≤ u-u^2/2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right pack hp]

theorem example_exponent :
    163 < (4*exp 10^2/9)*((1:ℝ)/1310720-(1/1310720)^2/2) := by
  have he : (2.718:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have hk := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718) he 10
  rw [← exp_nat_mul] at hk
  norm_num at hk
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (2.718:ℝ)^10) (by norm_num; exact hk : (2.718:ℝ)^10 ≤ exp 10) 2
  linarith only [h]

set_option maxRecDepth 4096 in
theorem decimal : exp (-163) < 1/((10:ℝ)^70) := by
  have h : (10:ℝ) < exp 2.32 := by
    have h1 : (2.718:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (1.08:ℝ) ≤ exp 0.08 := by linarith [add_one_le_exp (0.08:ℝ)]
    have h := mul_le_mul (pow_le_pow_left₀ (by norm_num) h1 2)
      (pow_le_pow_left₀ (by norm_num) h2 4) (by positivity) (by positivity)
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add] at h
    norm_num at h
    linarith
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) h.le 70
  rw [← exp_nat_mul] at ht
  rw [exp_neg, one_div, inv_lt_inv₀ (exp_pos _) (by positivity)]
  apply lt_of_le_of_lt ht
  exact exp_lt_exp.mpr (by norm_num)

set_option maxRecDepth 4096 in
theorem example_bound {m : ℕ} {c P : ℝ}
    (hc : (1:ℝ)/1310720 ≤ c) (pack : 4*exp 10^2/9 ≤ (m:ℝ))
    (bound : P ≤ rate c ^ m) : P < 1/((10:ℝ)^70) := by
  have h := block_bound (by norm_num) (by norm_num) hc pack bound
  apply lt_of_le_of_lt h
  apply lt_trans _ decimal
  exact exp_lt_exp.mpr (neg_lt_neg example_exponent)

/-- For couplings fading no faster than inverse area, packings
force at least a fixed loss per two-layer block. -/
theorem block_fading {m : ℕ} {a c P k : ℝ} (ha : 1 ≤ a) (hk : 0 < k) (hu : k ≤ 1)
    (hc : k/a^2 ≤ c) (pack : 4*a^2/9 ≤ (m:ℝ)) (bound : P ≤ rate c ^ m) :
    P ≤ exp (-(2*k/9)) := by
  have ha' : 0 < a := by linarith
  have ht : k/a^2 ≤ 1 := (div_le_iff₀ (by positivity : 0 < a^2)).mpr (by nlinarith)
  apply (block_bound (by positivity) ht hc pack bound).trans
  apply Real.exp_le_exp.mpr
  have h : k/a^2/2 ≤ k/a^2-(k/a^2)^2/2 := by
    nlinarith [show 0 < k/a^2 by positivity]
  have hi := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*a^2/9 by positivity)
  rw [show 4*a^2/9*(k/a^2/2) = 2*k/9 by field_simp; ring] at hi
  linarith

theorem repeated {P : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    (init : P 0 ≤ 1) (hp : ∀ n, 0 ≤ P n)
    (step : ∀ n, P (n+1) ≤ P n * exp (-(2*k/9))) :
    Tendsto P atTop (𝓝 0) := by
  have h : ∀ n, P n ≤ exp (-(2*k/9))^n := by
    intro n
    induction n with
    | zero => simpa using init
    | succ n ih =>
      rw [pow_succ]
      exact (step n).trans (mul_le_mul_of_nonneg_right ih (exp_pos _).le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (by linarith : -(2*k/9)<0))) hp h

/-- For the Gaussian converse, b is the initial variance and q is
the conditional variance at each probe. -/
theorem finite_cost (b q : ℕ → ℝ) (C : ℝ) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ n, ∑ i ∈ Finset.range n, b i ≤ C)
    (h : ∀ i, q i ≤ b i*(1+2*(∑ j ∈ Finset.range i, b j))) (n : ℕ) :
    exp (-(C*(1+2*C))) ≤ exp (-(∑ i ∈ Finset.range n, q i)) := by
  rw [exp_le_exp, neg_le_neg_iff]
  have hz : 0 ≤ C := by simpa using hc 0
  calc
    _ ≤ ∑ i ∈ Finset.range n, b i*(1+2*C) := by
      apply Finset.sum_le_sum
      intro i _
      exact (h i).trans (mul_le_mul_of_nonneg_left (by linarith [hc i]) (hb i))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hc n) (by positivity)

end
end ClockLocal
#print axioms ClockLocal.rate_pos
#print axioms ClockLocal.rate_eq
#print axioms ClockLocal.rate_lt
#print axioms ClockLocal.rate_decreases
#print axioms ClockLocal.symmetry
#print axioms ClockLocal.conjugate
#print axioms ClockLocal.jump_mass
#print axioms ClockLocal.row_integrable
#print axioms ClockLocal.ground_row
#print axioms ClockLocal.schur
#print axioms ClockLocal.row_int
#print axioms ClockLocal.kernel_bound
#print axioms ClockLocal.ground_integrable
#print axioms ClockLocal.attained
#print axioms ClockLocal.cap_moment
#print axioms ClockLocal.range_q
#print axioms ClockLocal.cosh_bound
#print axioms ClockLocal.gap
#print axioms ClockLocal.local_commutator
#print axioms ClockLocal.cross_separation
#print axioms ClockLocal.packing
#print axioms ClockLocal.rate_bound
#print axioms ClockLocal.block_bound
#print axioms ClockLocal.example_exponent
#print axioms ClockLocal.decimal
#print axioms ClockLocal.example_bound
#print axioms ClockLocal.block_fading
#print axioms ClockLocal.repeated
#print axioms ClockLocal.finite_cost
