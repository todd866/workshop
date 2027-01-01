import Mathlib

/-! A distance-independent field tail and a four-event inverse.
The cone transport formula, diagonal differentiation and interpretation
of the curvature are analytic arguments in CLOCK_TAIL_ECHO.md. -/
namespace ClockTailEcho
noncomputable section

/-- Jet identities after differentiating the interior and diagonal equations.
v,p,q,r are V and its derivatives of orders one, two and four. -/
theorem diagonal (v p q r : ℝ) (h0 : q/3 = v*v)
    (h2 : r/5 = q*v + 2*p*(p/2) + v*(q/3))
    (hd : r = 6*(p^2 + v*q)) :
    q = 3*v^2 ∧ p^2 = 2*v^3 := by
  have h : q = 3*v^2 := by linarith
  exact ⟨h,by linarith [congrArg (fun x : ℝ => x*v) h]⟩

theorem nonnegative (v p : ℝ) (h : p^2 = 2*v^3) : 0 ≤ v := by
  by_contra! hn
  nlinarith [mul_neg_of_neg_of_pos hn (sq_pos_of_neg hn),sq_nonneg p]

/-- The reciprocal pole coordinate τ = −2V/V' has unit derivative. -/
theorem pole (v p q : ℝ) (hv : 0 < v) (hq : q = 3*v^2) (hp : p^2 = 2*v^3) :
    p ≠ 0 ∧ (-2)*(p*p-v*q)/p^2 = 1 ∧ v * (-2*v/p)^2 = 2 := by
  have hn : p ≠ 0 := by
    intro he
    rw [he] at hp
    nlinarith [show 0 < v^3 by positivity]
  refine ⟨hn,?_,?_⟩
  · rw [div_eq_iff (pow_ne_zero 2 hn)]
    rw [hq]
    linarith
  · field_simp
    linarith

/-- The explicit nonzero tail satisfies the two scalar equations for the
boundary and homogeneous interior after the null singularity is removed. -/
theorem tail (t s : ℝ) (ht : t ≠ 0) (hs : s ≠ 0) (hd : t-s ≠ 0) :
    (2/s-2/t)/(t-s) = 2/(t*s) ∧ 4/(t^3*s) = (2/t^2)*(2/(t*s)) := by
  constructor <;> field_simp
  ring

/-- Recover curvature from a triangle in a positive response graph. -/
theorem triangle (x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    12 * (1/(x*y)) * (1/(x*z)) / (1/(y*z)) = 12/x^2 := by
  field_simp

def gap (t : ℝ) := 3*t^2 + 3*t + 1
def side (x : ℝ) : Prop := 0 < x ∨ x < -3
def shape (c x : ℝ) := (c*gap x + gap (x+1))/gap (x+2)

theorem gap_pos (x : ℝ) : 0 < gap x := by
  unfold gap
  nlinarith [sq_nonneg (2*x+1)]

theorem cubic_gap (b d x : ℝ) :
    (b + d*(x+1)^3) - (b + d*x^3) = d*gap x := by
  unfold gap
  ring

theorem shape_pos_side (c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    shape c x < c+1 := by
  unfold shape
  rw [div_lt_iff₀ (gap_pos _)]
  unfold gap
  nlinarith

theorem shape_neg_side (c x : ℝ) (hc : 0 < c) (hx : x < -3) :
    c+1 < shape c x := by
  unfold shape
  rw [lt_div_iff₀ (gap_pos _)]
  unfold gap
  nlinarith

theorem cross (c x y : ℝ) :
    (c*gap y + gap (y+1))*gap (x+2) - (c*gap x + gap (x+1))*gap (y+2) =
    (y-x)*(c*(36*x*y + 54*(x+y) + 42) + (18*x*y + 36*(x+y) + 66)) := by
  unfold gap
  ring

theorem shape_order (c x y : ℝ) (hc : 0 < c) (h : x < y)
    (hs : (0 < x ∧ 0 < y) ∨ (x < -3 ∧ y < -3)) : shape c x < shape c y := by
  have hp : 0 < 36*x*y + 54*(x+y) + 42 ∧ 0 < 18*x*y + 36*(x+y) + 66 := by
    rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · constructor <;> nlinarith
    · have hxy := mul_pos_of_neg_of_neg (show x+3 < 0 by linarith) (show y+3 < 0 by linarith)
      constructor <;> nlinarith
  unfold shape
  rw [div_lt_div_iff₀ (gap_pos _) (gap_pos _), ← sub_pos, cross]
  exact mul_pos (sub_pos.mpr h) (add_pos (mul_pos hc hp.1) hp.2)

theorem shape_unique (c x y : ℝ) (hc : 0 < c) (hx : side x) (hy : side y)
    (he : shape c x = shape c y) : x = y := by
  have hs : (0 < x ∧ 0 < y) ∨ (x < -3 ∧ y < -3) := by
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact Or.inl ⟨hx,hy⟩
    · linarith [shape_pos_side c x hc hx,shape_neg_side c y hc hy]
    · linarith [shape_neg_side c x hc hx,shape_pos_side c y hc hy]
    · exact Or.inr ⟨hx,hy⟩
  rcases lt_trichotomy x y with h|h|h
  · linarith [shape_order c x y hc h hs]
  · exact h
  · have hs' : (0 < y ∧ 0 < x) ∨ (y < -3 ∧ x < -3) := by tauto
    linarith [shape_order c y x hc h hs']

/-- P,Q,R are reciprocal normalized response magnitudes for pairs 02,03,13.
The path has been oriented so that Z₁ > Z₀. -/
structure Fit (P Q R : ℝ) where
  x : ℝ
  b : ℝ
  d : ℝ
  z : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  hx : side x
  hd : 0 < d
  hz : 0 < z
  hu : 0 < u
  hv : 0 < v
  hw : 0 < w
  base : z = b + d*x^3
  step0 : u - z = d*gap x
  step1 : v - u = d*gap (x+1)
  step2 : w - v = d*gap (x+2)
  hP : P = z*v
  hQ : Q = z*w
  hR : R = u*w

variable {P Q R : ℝ}

theorem Fit.increasing (f : Fit P Q R) : 0 < P ∧ P < Q ∧ Q < R := by
  simp only [f.hP,f.hQ,f.hR]
  have hu := mul_pos f.hd (gap_pos f.x)
  have hw := mul_pos f.hd (gap_pos (f.x+2))
  exact ⟨mul_pos f.hz f.hv,mul_lt_mul_of_pos_left (by linarith [f.step2]) f.hz,
    mul_lt_mul_of_pos_right (by linarith [f.step0]) f.hw⟩

theorem Fit.first (f : Fit P Q R) : R/(R-Q) * gap f.x = f.u/f.d := by
  have h1 : R-Q = f.d*gap f.x*f.w := by simp only [f.hR,f.hQ,← f.step0]; ring
  have h2 : 0 < gap f.x := gap_pos _
  have h3 := f.hd
  have h4 := f.hw
  rw [h1]
  simp only [f.hR]
  field_simp

theorem Fit.second (f : Fit P Q R) : P/(Q-P) * gap (f.x+2) = f.v/f.d := by
  have h1 : Q-P = f.z*(f.d*gap (f.x+2)) := by simp only [f.hQ,f.hP,← f.step2]; ring
  have h2 : 0 < gap (f.x+2) := gap_pos _
  have h3 := f.hd
  have h4 := f.hz
  rw [h1]
  simp only [f.hP]
  field_simp

theorem Fit.recover_shape (f : Fit P Q R) :
    shape (R/(R-Q)) f.x = P/(Q-P) := by
  unfold shape
  rw [div_eq_iff (gap_pos _).ne',f.first,f.second]
  have h := f.hd
  field_simp
  linarith [f.step1]

theorem four_events (f g : Fit P Q R) :
    f.x = g.x ∧ f.d = g.d ∧ f.b = g.b := by
  obtain ⟨hP,hQ,hR⟩ := f.increasing
  have hc : 0 < R/(R-Q) := div_pos (by linarith) (by linarith)
  have ex := shape_unique _ _ _ hc f.hx g.hx (f.recover_shape.trans g.recover_shape.symm)
  have eu : f.u/f.d = g.u/g.d := by rw [← f.first,← g.first,ex]
  have ev : f.v/f.d = g.v/g.d := by rw [← f.second,← g.second,ex]
  have ez : f.z/f.d = g.z/g.d := by
    have h1 : f.z/f.d = f.u/f.d - gap f.x := by
      have hd := f.hd
      field_simp
      linarith [f.step0]
    have h2 : g.z/g.d = g.u/g.d - gap g.x := by
      have hd := g.hd
      field_simp
      linarith [g.step0]
    rw [h1,h2,eu,ex]
  have ep : P / f.d^2 = P / g.d^2 := by
    calc
      _ = f.z/f.d * (f.v/f.d) := by simp only [f.hP]; ring
      _ = g.z/g.d * (g.v/g.d) := by rw [ev,ez]
      _ = _ := by simp only [g.hP]; ring
  have hd1 := f.hd
  have hd2 := g.hd
  rw [div_eq_div_iff (by positivity) (by positivity)] at ep
  have eq := mul_left_cancel₀ hP.ne' ep
  have ed : f.d = g.d := by nlinarith
  rw [ed] at ez
  have ez' := (div_left_inj₀ hd2.ne').mp ez
  rw [f.base,g.base,ex,ed] at ez'
  exact ⟨ex,ed,by linarith⟩

/-- Einstein tensor data with sign-independent H². -/
theorem curvature (z b : ℝ) (hz : 0 < z) :
    6*((-6)*(z-b)*(z-3*b)/z^4 + 2*((2*z-3*b)/z^2)^2) = 12/z^2 := by
  field_simp
  ring

theorem hubble_change (z b : ℝ) (hz : 0 < z) :
    (-2/z^2+6*b/z^3)*(3*(z-b)/z) = -6*(z-b)*(z-3*b)/z^4 := by
  field_simp
  ring

theorem effective_pressure (z b : ℝ) (hz : 0 < z) :
    -2*(-6*(z-b)*(z-3*b)/z^4)-3*((2*z-3*b)/z^2)^2 =
      3*b*(3*b-4*z)/z^4 := by
  field_simp
  ring

theorem reverse_path (b d x j : ℝ) :
    b+d*(x+(3-j))^3 = b+(-d)*((-(x+3))+j)^3 := by ring

theorem proper_primitive (b d y : ℝ) (hy : y ≠ 0) :
    d*y^2+b/y = (b+d*y^3)/y := by field_simp; ring

theorem degenerate (b x y : ℝ) :
    b+(0:ℝ)*x^3 = b+(0:ℝ)*y^3 := by simp

/-- Removing one event permits equal responses with different curvature at
the first event, even when both models are nonconstant. -/
theorem three_events :
    let z := fun b d x j : ℝ => b + d*(x+j)^3
    z 0 1 1 0 * z 0 1 1 2 = z (81/52) (23/52) 1 0 * z (81/52) (23/52) 1 2 ∧
    12/(z 0 1 1 0)^2 ≠ 12/(z (81/52) (23/52) 1 0)^2 := by
  norm_num

/-- With calibrated direct-front coefficients, two end lengths and
the only timelike product fix the pole offset on the positive branch. -/
theorem front_offset (x y l r : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hl : 0 < l) (hr : 0 < r) (hp : x*l*((x+2)*r) = y*l*((y+2)*r)) :
    x = y := by
  have h : (x-y)*(x+y+2)*(l*r) = 0 := by linarith
  have ha : (x-y)*(x+y+2) = 0 := (mul_eq_zero.mp h).resolve_right (mul_pos hl hr).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right (by linarith))

def residual (x l m r : ℝ) : ℝ :=
  (x*m+m-x*l)*gap (x+1) - ((x+2)*r-(x+1)*m)*gap x

theorem front_fit (x l m r d : ℝ)
    (h1 : (x+1)*m-x*l = d*gap x) (h2 : (x+2)*r-(x+1)*m = d*gap (x+1)) :
    residual x l m r = 0 := by
  unfold residual
  rw [show x*m+m-x*l = d*gap x by linarith, h2]
  ring

theorem front_reversal (x l m r : ℝ) :
    residual x l m r - residual x r m l = 2*(l-r) := by
  unfold residual gap
  ring

theorem front_ambiguity (x l m r : ℝ) (hp : residual x l m r = 0)
    (hm : residual x r m l = 0) : l = r := by
  linarith [front_reversal x l m r]

theorem front_parameters (x b d b' d' : ℝ)
    (h : b+d*x^3 = b'+d'*x^3)
    (k : b+d*(x+1)^3 = b'+d'*(x+1)^3) : d = d' ∧ b = b' := by
  have eg : d*gap x = d'*gap x := by
    rw [← cubic_gap b,← cubic_gap b',h,k]
  have hd := mul_right_cancel₀ (gap_pos x).ne' eg
  rw [hd] at h
  exact ⟨hd,by linarith⟩

theorem two_fronts_insufficient :
    let len := fun b d x : ℝ => (b+d*x^3)/x
    len (6/7) (1/7) 1 = len (30/19) (1/19) 2 ∧
    len (6/7) (1/7) 2 = len (30/19) (1/19) 3 ∧
    12/((6/7:ℝ)+(1/7)*1^3)^2 ≠ 12/((30/19:ℝ)+(1/19)*2^3)^2 := by norm_num

theorem dust_interval (d x : ℝ) :
    d*(x+3)^3/3-d*x^3/3 = (d*(x+3)^3-d*x^3)/3 := by ring

theorem constant_interval_ambiguity :
    Real.log ((1+3)/1) ≠ Real.log ((3+3)/3) := by
  exact ne_of_gt (Real.log_lt_log (by norm_num) (by norm_num))

/-- Transform the homogeneous mode to the logarithm of distance from the
pole. The formula uses positive pole distance as the independent variable. -/
theorem carrier_first (t : ℝ) (ht : 0 < t) (f g : ℝ → ℝ)
    (hf : HasDerivAt f (g (Real.log t)) (Real.log t)) :
    HasDerivAt (fun u => √u * f (Real.log u))
      ((f (Real.log t)/2 + g (Real.log t))/√t) t := by
  have hs := Real.sqrt_pos.mpr ht
  convert (Real.hasDerivAt_sqrt ht.ne').mul
    (hf.comp t (Real.hasDerivAt_log ht.ne')) using 1
  · rfl
  · simp only [Function.comp_apply]
    field_simp
    ring_nf
    rw [Real.sq_sqrt ht.le]

theorem carrier_second (t : ℝ) (ht : 0 < t) (f g : ℝ → ℝ) (w : ℝ)
    (hf : HasDerivAt f (g (Real.log t)) (Real.log t))
    (hg : HasDerivAt g (-w^2*f (Real.log t)) (Real.log t)) :
    HasDerivAt (fun u => (f (Real.log u)/2 + g (Real.log u))/√u)
      (-((w^2+1/4)/t^2)*(√t*f (Real.log t))) t := by
  have hs := Real.sqrt_pos.mpr ht
  have hl := Real.hasDerivAt_log ht.ne'
  have h := (((hf.comp t hl).div_const 2).add (hg.comp t hl)).div
    (Real.hasDerivAt_sqrt ht.ne') hs.ne'
  convert h using 1
  · rfl
  · simp only [Pi.add_apply, Function.comp_apply]
    field_simp
    ring_nf
    have hp : (√t)^4 = t^2 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt ht.le]
    rw [hp, Real.sq_sqrt ht.le]
    ring

theorem coupling (ξ w : ℝ) (hw : w^2 = 12*ξ-9/4) (hp : 0 < w) :
    3/16 < ξ ∧ w^2+1/4 = 2*(6*ξ-1) := by
  constructor <;> nlinarith

theorem cycle_budget (w m u v : ℝ) (hm : 0 < m)
    (hu : 2*√Real.pi*w ≤ m*u) (hv : 2*√Real.pi*w ≤ m*v)
    (hgap : u+v < 2*Real.pi) :
    2*w < m*√Real.pi := by
  have hs := Real.sqrt_pos.mpr Real.pi_pos
  have h : 2*w*√Real.pi < m*Real.pi := by nlinarith
  apply lt_of_mul_lt_mul_right _ hs.le
  rw [mul_assoc m, ← sq,Real.sq_sqrt Real.pi_pos.le]
  exact h

theorem dust_radius_decay (c d q : ℝ) (hc : 0 < c) (hd : 0 < d) (hq : 1 < q) :
    c/(d*q) < c/d := by
  exact div_lt_div_of_pos_left hc hd (by nlinarith)

/-- A uniformly Lipschitz off-at-zero receiver loses its unit pulses as
the amplitude decays. R bounds the initial amplitude times gate constants. -/
theorem finite_detection (R q : ℝ) (hq : 0 ≤ q) (hq' : q < 1)
    (charge : ℕ → ℝ) (hc : ∀ n, |charge n| ≤ R*q^n) :
    ∃ N : ℕ, ∀ n ≥ N, |charge n| < 1 := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul R
  rw [mul_zero] at h
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds zero_lt_one))
  exact ⟨N,fun n hn => lt_of_le_of_lt (hc n) (hN n hn)⟩

theorem pulse_spacing (w m t : ℝ) (hw : 0 < w) (hm : 0 < m)
    (h : 2*w < m*√Real.pi) (ht : t = 2*Real.pi/w) :
    4*√Real.pi/m < t := by
  rw [ht,div_lt_div_iff₀ hm hw]
  have h' := mul_lt_mul_of_pos_right h (Real.sqrt_pos.mpr Real.pi_pos)
  rw [mul_assoc m,← sq, Real.sq_sqrt Real.pi_pos.le] at h'
  linarith

end
end ClockTailEcho

#print axioms ClockTailEcho.diagonal
#print axioms ClockTailEcho.nonnegative
#print axioms ClockTailEcho.pole
#print axioms ClockTailEcho.tail
#print axioms ClockTailEcho.triangle
#print axioms ClockTailEcho.gap_pos
#print axioms ClockTailEcho.cubic_gap
#print axioms ClockTailEcho.shape_pos_side
#print axioms ClockTailEcho.shape_neg_side
#print axioms ClockTailEcho.cross
#print axioms ClockTailEcho.shape_order
#print axioms ClockTailEcho.shape_unique
#print axioms ClockTailEcho.Fit
#print axioms ClockTailEcho.Fit
#print axioms ClockTailEcho.Fit
#print axioms ClockTailEcho.Fit
#print axioms ClockTailEcho.four_events
#print axioms ClockTailEcho.curvature
#print axioms ClockTailEcho.hubble_change
#print axioms ClockTailEcho.effective_pressure
#print axioms ClockTailEcho.reverse_path
#print axioms ClockTailEcho.proper_primitive
#print axioms ClockTailEcho.degenerate
#print axioms ClockTailEcho.three_events
#print axioms ClockTailEcho.front_offset
#print axioms ClockTailEcho.front_fit
#print axioms ClockTailEcho.front_reversal
#print axioms ClockTailEcho.front_ambiguity
#print axioms ClockTailEcho.front_parameters
#print axioms ClockTailEcho.two_fronts_insufficient
#print axioms ClockTailEcho.dust_interval
#print axioms ClockTailEcho.constant_interval_ambiguity
#print axioms ClockTailEcho.carrier_first
#print axioms ClockTailEcho.carrier_second
#print axioms ClockTailEcho.coupling
#print axioms ClockTailEcho.cycle_budget
#print axioms ClockTailEcho.dust_radius_decay
#print axioms ClockTailEcho.finite_detection
#print axioms ClockTailEcho.pulse_spacing
