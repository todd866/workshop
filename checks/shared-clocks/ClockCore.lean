import Mathlib

/-! A homogeneous Einstein–scalar core, using the scalar as independent
coordinate. See CLOCK_CORE.md for the initial-value and asymptotic arguments. -/
namespace ClockCore
noncomputable section
open Set Real Finset
theorem rise {w : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (dw : ∀ x ∈ Icc a b, ∃ d, HasDerivAt w d x ∧ 0 ≤ d) : w a ≤ w b := by
  rcases ab.eq_or_lt with e|lt
  · rw [e]
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope w lt
    (fun x hx => (dw x hx).choose_spec.1.continuousAt.continuousWithinAt)
    (fun x hx => (dw x (Ioo_subset_Icc_self hx)).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨d,hd,h⟩ := dw x (Ioo_subset_Icc_self hx)
  rw [hd.deriv] at he
  rw [he, le_div_iff₀ (sub_pos.mpr lt), zero_mul] at h
  exact sub_nonneg.mp h


/-- α = √(κ/6). The expanding homogeneous branch is parametrised by
the displacement x, with v=dx/dt>0. -/
structure Branch where
  α : ℝ
  H : ℝ → ℝ
  v : ℝ → ℝ
  a : ℝ → ℝ
  η : ℝ → ℝ
  alpha : 0 < α
  vel : ∀ x ≥ 0, 0 < v x
  scale : ∀ x ≥ 0, 0 < a x
  energy : ∀ x ≥ 0, α*v x ≤ H x
  free : ∀ x ≥ 1, H x = α*v x
  dH : ∀ x ≥ 0, HasDerivAt H (-3*α^2*v x) x
  da : ∀ x ≥ 0, HasDerivAt a (a x*H x/v x) x
  dη : ∀ x ≥ 0, HasDerivAt η (1/(a x*v x)) x

variable (e : Branch)

theorem floor (x : ℝ) (hx : 0 ≤ x) :
    e.H 0 ≤ exp (3*e.α*x)*e.H x := by
  have g := rise (w := fun s => exp (3*e.α*s)*e.H s) hx (by
    intro s hs
    refine ⟨_,(((hasDerivAt_id' s).const_mul (3*e.α)).exp).mul (e.dH s hs.1),?_⟩
    have h := mul_nonneg (mul_pos (exp_pos (3*e.α*s)) e.alpha).le
      (sub_nonneg.mpr (e.energy s hs.1))
    linarith only [h])
  simpa using g

theorem Hpos {x : ℝ} (hx : 0 ≤ x) : 0 < e.H x :=
  (mul_pos e.alpha (e.vel _ hx)).trans_le (e.energy x hx)

def balance (R x : ℝ) := e.a x * e.H x * (R-e.η x)

theorem slope (R x : ℝ) (hx : 1 ≤ x) :
    HasDerivAt (balance e R) (-e.α*(1+2*balance e R x)) x := by
  have hz : 0 ≤ x := by linarith
  have ha := e.scale x hz
  have hv := e.vel x hz
  convert ((e.da x hz).mul (e.dH x hz)).mul ((e.dη x hz).const_sub R) using 1 <;> try rfl
  unfold balance
  simp only [Pi.mul_apply, e.free x hx]
  field_simp
  ring

theorem plateau (R x : ℝ) (hx : 1 ≤ x) :
    exp (2*e.α*(x-1)) * (1+2*balance e R x) = 1+2*balance e R 1 := by
  let w := fun s => exp (2*e.α*(s-1)) * (1+2*balance e R s)
  have d (s : ℝ) (hs : s ∈ Icc 1 x) : HasDerivAt w 0 s := by
    convert ((((hasDerivAt_id' s).sub_const 1).const_mul (2*e.α)).exp).mul
      (((slope e R s hs.1).const_mul 2).const_add 1) using 1
    ring
  have b := rise (w := w) hx fun s hs => ⟨_,d s hs,le_rfl⟩
  have c := rise (w := fun s => -w s) hx fun s hs => ⟨_,(d s hs).neg,by simp⟩
  have k : w x = w 1 := le_antisymm (neg_le_neg_iff.mp c) b
  simpa [w] using k

/-- The centre is strictly in the homogeneous domain up to this
field level iff its remaining conformal distance is sufficient. -/
theorem protected_iff (R x : ℝ) (hx : 1 ≤ x) :
    e.η x < R ↔ exp (2*e.α*(x-1)) < 1+2*balance e R 1 := by
  have hz : 0 ≤ x := by linarith
  have p : 0 < e.a x * e.H x := mul_pos (e.scale _ hz) (Hpos e hz)
  have g := plateau e R x hx
  rw [← g,lt_mul_iff_one_lt_right (exp_pos _),show (1:ℝ) < 1+2*balance e R x ↔
    0 < balance e R x by constructor <;> intro h <;> linarith]
  unfold balance
  rw [mul_pos_iff_of_pos_left p,sub_pos]

def room (R : ℝ) := log (1+2*balance e R 1)/(2*e.α)

theorem exact_reach {R x : ℝ} (hr : e.η 1 < R) (hx : 1 ≤ x) :
    e.η x < R ↔ x-1 < room e R := by
  have b : 0 < balance e R 1 := mul_pos
    (mul_pos (e.scale _ (by norm_num)) (Hpos e (by norm_num))) (sub_pos.mpr hr)
  have k : 0 < 1+2*balance e R 1 := by linarith
  unfold room
  rw [protected_iff e _ _ hx,lt_div_iff₀ (by linarith [e.alpha] : 0 < 2*e.α),
    Real.lt_log_iff_exp_lt k,mul_comm (x-1)]

theorem critical_identity (a H h η : ℝ) (ha : 0 < a) (hh : 0 < h) :
    a*H*(1/h-η) = H/h+a*H*(1/h-η-1/(a*h)) := by
  field_simp
  ring

/-- Normal form at the top. D=H/h−1. -/
theorem surplus (x v D : ℝ)
    (h : (1+D)^2 = (1-x)^3*(1+3*x)+6*v^2) :
    D = 3*(v^2-x^2)+4*x^3-3*x^4/2-D^2/2 := by
  linarith only [h]

def growth (h x v : ℝ) := x-3*h*v
def rest (h x v D : ℝ) := -2*x^2+x^3-3*h*D*v

theorem split (h x v D : ℝ) :
    x*(1-x)^2-3*h*(1+D)*v = growth h x v+rest h x v D := by
  unfold growth rest; ring

def Q (A B C x v : ℝ) := A*v^2+B*x*v+C*x^2
def Qx (B C x v : ℝ) := B*v+2*C*x
def Qv (A B x v : ℝ) := 2*A*v+B*x

theorem quadratic (h A B C x v : ℝ)
    (a : 7*h*A-B = 3) (b : 4*h*B-2*A-2*C = 0) (c : h*C-B = -3) :
    h*Q A B C x v - v*Qx B C x v-growth h x v*Qv A B x v = 3*(v^2-x^2) := by
  unfold Q Qx Qv growth
  linear_combination v^2*a+x*v*b+x^2*c

theorem leading (h A B C : ℝ)
    (a : 7*h*A-B = 3) (b : 4*h*B-2*A-2*C = 0) (c : h*C-B = -3) :
    h*(7*h^2-4)*A = 3*(h^2-1) := by
  linear_combination (h^2-1/2)*a+h/4*b+1/2*c

theorem resonance (h lam : ℝ) (hh : 0 < h) (hl : 0 < lam)
    (g : lam*(lam+3*h) = 1) : 2*lam < h ↔ 4 < 7*h^2 := by
  have z : 0 < 2*lam+7*h := by linarith
  rw [← mul_lt_mul_iff_left₀ z]
  constructor <;> intro a <;> nlinarith

theorem cube_source (x v D : ℝ)
    (s : (1+D)^2 = (1-x)^3*(1+3*x)+6*v^2) :
    D+v*Qx (-3) (-6) x v+(growth 1 x v+rest 1 x v D)*Qv 0 (-3) x v -
      (1+D)*Q 0 (-3) (-6) x v =
      10*x^3-9*x^4/2-D^2/2+D*(12*x*v+6*x^2) := by
  unfold Q Qx Qv growth rest
  linarith only [surplus x v D s]

def cubic (x v : ℝ) := (20*v^3+200*x*v^2+670*x^2*v+760*x^3)/9

theorem cube_cancel (x v : ℝ) :
    cubic x v-v*((200*v^2+1340*x*v+2280*x^2)/9)-
      growth 1 x v*((60*v^2+400*x*v+670*x^2)/9) = 10*x^3 := by
  unfold cubic growth; ring

theorem cube_launch (g : ℝ) : Q 0 (-3) (-6) 0 g + cubic 0 g = 20/9*g^3 := by
  unfold Q cubic; ring

theorem slower (lam : ℝ) (h : lam*(lam+3)=1) (l : 0 < lam) : 3*lam < 1 ∧ 1 < 4*lam := by
  constructor <;> nlinarith

/-- The initial radius needed for a chosen phase, strictly before
any incoming light signal from the transition outside the core. -/
def radius (x : ℝ) := e.η 1 + (exp (2*e.α*(x-1))-1)/(2*e.a 1*e.H 1)

theorem required (R x : ℝ) (hx : 1 ≤ x) :
    e.η x < R ↔ radius e x < R := by
  have p : 0 < 2*e.a 1*e.H 1 := mul_pos
    (mul_pos (by norm_num) (e.scale _ (by norm_num))) (Hpos e (by norm_num))
  rw [protected_iff e R x hx,radius,← lt_sub_iff_add_lt',div_lt_iff₀ p]
  unfold balance
  constructor <;> intro k <;> linarith

/-- Transfer the analytically bounded growth of aH into a phase
envelope. D and B are independent of g along the small-kick branch. -/
theorem envelope {x R g D B : ℝ} (hx : 1 ≤ x) (hr : e.η x < R)
    (hg : 0 < g) (hg' : g ≤ 1) (hd : 0 ≤ D) (hb : 0 < B)
    (cap : 2*balance e R 1 ≤ D*exp (B*log (1/g))) :
    x-1 ≤ log (1+D)/(2*e.α) + (B/(2*e.α))*log (1/g) := by
  have a := (protected_iff e R x hx).mp hr
  have c : 0 ≤ log (1/g) := log_nonneg ((le_div_iff₀ hg).mpr (by linarith))
  have k := Real.one_le_exp_iff.mpr (mul_nonneg hb.le c)
  have j : 2*e.α*(x-1) ≤ log (1+D)+B*log (1/g) := by
    rw [← exp_le_exp,exp_add,exp_log (by positivity : 0 < 1+D)]
    linarith
  have v := e.alpha
  field_simp
  linarith

/-- Finite spectral preparation. The eigenvalue z has already been
centred and divided by ℏ. The two kicks differ only in sign. -/
def kick (x : ℝ) (c : ℂ) :=
  ((Real.cos x : ℂ) + (Real.sin x : ℂ)*Complex.I) * c

theorem phase_gap (x : ℝ) (c : ℂ) :
    ‖kick x c - kick (-x) c‖^2 ≤ 4*x^2*‖c‖^2 := by
  have a : kick x c - kick (-x) c = 2*(Real.sin x : ℂ)*Complex.I*c := by
    unfold kick
    rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [a,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_I,
    Real.norm_eq_abs,mul_one]
  norm_num
  have g := pow_le_pow_left₀ (abs_nonneg (Real.sin x)) (Real.abs_sin_le_abs (x := x)) 2
  rw [sq_abs,sq_abs] at g
  rw [mul_pow,mul_pow,sq_abs]
  nlinarith only [mul_le_mul_of_nonneg_right g (sq_nonneg ‖c‖)]

def variance {ι : Type} [Fintype ι] (c : ι → ℂ) (z : ι → ℝ) :=
  ∑ i, z i^2 * ‖c i‖^2

theorem input_gap {ι : Type} [Fintype ι] (c : ι → ℂ) (z : ι → ℝ) (g : ℝ) :
    ∑ i, ‖kick (g*z i) (c i)-kick (-(g*z i)) (c i)‖^2 ≤ 4*g^2*variance c z := by
  unfold variance
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (phase_gap _ _).trans (by apply le_of_eq; ring)

def score {ι : Type} [Fintype ι] (m : ι → ℝ) (x : ι → ℂ) :=
  ∑ i, m i * ‖x i‖^2

/-- Any bounded score on detector outcomes, with ancillas allowed. -/
theorem output_gap {ι : Type} [Fintype ι] (m : ι → ℝ) (x y : ι → ℂ)
    (hm : ∀ i, |m i| ≤ 1)
    (hx : ∑ i, ‖x i‖^2 = 1) (hy : ∑ i, ‖y i‖^2 = 1) :
    (score m x-score m y)^2 ≤ 4*∑ i, ‖x i-y i‖^2 := by
  let d := fun i => ‖x i-y i‖
  let b := fun i => ‖x i‖+‖y i‖
  have g : |score m x-score m y| ≤ ∑ i, d i*b i := by
    unfold score
    rw [← sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [← mul_sub, sq_sub_sq, abs_mul, abs_mul,abs_of_nonneg
      (show 0 ≤ ‖x i‖+‖y i‖ by positivity)]
    apply (mul_le_of_le_one_left (by positivity) (hm i)).trans
    rw [mul_comm (‖x i‖ + ‖y i‖)]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (x i) (y i))
      (add_nonneg (norm_nonneg (x i)) (norm_nonneg (y i)))
  have k : ∑ i, b i^2 ≤ 4 := by
    calc
      _ ≤ ∑ i, (2*‖x i‖^2+2*‖y i‖^2) := by
        apply sum_le_sum
        intro i _
        unfold b
        nlinarith [sq_nonneg (‖x i‖-‖y i‖)]
      _ = 4 := by rw [sum_add_distrib,← mul_sum,← mul_sum,hx,hy]; norm_num
  have p := pow_le_pow_left₀ (abs_nonneg _) g 2
  rw [sq_abs] at p
  apply (p.trans (Finset.sum_mul_sq_le_sq_mul_sq univ d b)).trans
  rw [mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left k (by positivity)

theorem detect {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → ℂ) (z : ι → ℝ) (m : κ → ℝ) (x y : κ → ℂ)
    (hm : ∀ i, |m i| ≤ 1)
    (hx : ∑ i, ‖x i‖^2 = 1) (hy : ∑ i, ‖y i‖^2 = 1)
    {g σ ε : ℝ} (hg : 0 ≤ g) (hs : 0 ≤ σ) (hv : variance c z ≤ σ^2)
    (iso : ∑ i, ‖x i-y i‖^2 ≤ ∑ i, ‖kick (g*z i) (c i)-kick (-(g*z i)) (c i)‖^2)
    (read : 2*(1-2*ε) ≤ score m x-score m y) :
    1-2*ε ≤ 2*g*σ := by
  have gap := output_gap m x y hm hx hy
  have k := (iso.trans (input_gap c z g)).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))
  by_contra! h
  have s : 4*g*σ < score m x-score m y := by linarith
  have t := sq_lt_sq₀ (show 0 ≤ 4*g*σ by positivity) (le_trans (by positivity) s.le) |>.mpr s
  linarith only [t,k,gap]

/-- If a device is required to preserve the sign and also realise
the supplied classical upper envelope, preparation spread must grow. -/
theorem cost {K C X g σ ε : ℝ} (hk : 0 < K) (hg : 0 < g)
    (hε : ε < 1/2) (sign : 1-2*ε ≤ 2*g*σ)
    (phase : X ≤ C+K*log (1/g)) :
    (1-2*ε)/2*exp ((X-C)/K) ≤ σ := by
  have e : (X-C)/K ≤ log (1/g) := (div_le_iff₀ hk).mpr (by linarith)
  have s := exp_le_exp.mpr e
  rw [exp_log (by positivity : 0 < 1/g)] at s
  apply (mul_le_mul_of_nonneg_left s (show 0 ≤ (1-2*ε)/2 by linarith)).trans
  field_simp
  linarith

/-- A common readout after either kick in the same reversible device.
The classical cap and quantum encoding must apply to this same g. -/
theorem joint {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → ℂ) (z : ι → ℝ) (m : κ → ℝ) (x y : κ → ℂ)
    (hm : ∀ i, |m i| ≤ 1)
    (hx : ∑ i, ‖x i‖^2 = 1) (hy : ∑ i, ‖y i‖^2 = 1)
    {g σ ε : ℝ} (hg : 0 < g) (hs : 0 ≤ σ) (hv : variance c z ≤ σ^2)
    (iso : ∑ i, ‖x i-y i‖^2 ≤ ∑ i, ‖kick (g*z i) (c i)-kick (-(g*z i)) (c i)‖^2)
    (read : 2*(1-2*ε) ≤ score m x-score m y) (hε : ε < 1/2)
    {u R D B : ℝ} (hu : 1 ≤ u) (hr : e.η u < R) (hg' : g ≤ 1)
    (hd : 0 ≤ D) (hb : 0 < B)
    (cap : 2*balance e R 1 ≤ D*exp (B*log (1/g))) :
    (1-2*ε)/2 * exp ((u-1-log (1+D)/(2*e.α))/(B/(2*e.α))) ≤ σ := by
  have det := detect c z m x y hm hx hy hg.le hs hv iso read
  exact cost (div_pos hb (mul_pos (by norm_num) e.alpha)) hg hε det
    (envelope e hu hr hg hg' hd hb cap)

end
end ClockCore
#print axioms ClockCore.rise
#print axioms ClockCore.floor
#print axioms ClockCore.Hpos
#print axioms ClockCore.slope
#print axioms ClockCore.plateau
#print axioms ClockCore.protected_iff
#print axioms ClockCore.exact_reach
#print axioms ClockCore.critical_identity
#print axioms ClockCore.surplus
#print axioms ClockCore.split
#print axioms ClockCore.quadratic
#print axioms ClockCore.leading
#print axioms ClockCore.resonance
#print axioms ClockCore.cube_source
#print axioms ClockCore.cube_cancel
#print axioms ClockCore.cube_launch
#print axioms ClockCore.slower
#print axioms ClockCore.required
#print axioms ClockCore.envelope
#print axioms ClockCore.phase_gap
#print axioms ClockCore.input_gap
#print axioms ClockCore.output_gap
#print axioms ClockCore.detect
#print axioms ClockCore.cost
#print axioms ClockCore.joint
