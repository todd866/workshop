import Mathlib

/-! Scalar parts of CLOCK_SQUEEZE.md. The state space, covariance spectrum,
Wick formula and homogeneous field reduction are analytic inputs. -/
namespace ClockSqueeze
open Set
noncomputable section

theorem determinant (v u c : ℝ) :
    (v+u)^2 - (v-u)^2 - (-2*c)^2 = 4*(v*u-c^2) := by ring

theorem invariant_derivative (P r s g w : ℝ) :
    2*P*(-g*r) - 2*r*(w*s-g*P) - 2*s*(-w*r) = 0 := by ring

theorem angular_cap {P r s ν : ℝ} (h : ν^2 ≤ P^2-r^2-s^2) :
    r^2 + ν^2 ≤ P^2 := by nlinarith [sq_nonneg s]

theorem acceleration_cost {P r ν : ℝ} (hp : 0 < P)
    (h : r^2 + ν^2 ≤ P^2) (ha : P + 3*r < 0) : 9*ν^2 < 8*P^2 := by
  nlinarith [mul_neg_of_pos_of_neg (show 0 < P-3*r by linarith) ha]

theorem classical_match (v u c : ℝ) :
    32*v^2 + 8*u^2 - 32*c^2 = 2*(4*v-2*u)^2 + 32*(v*u-c^2) := by ring

theorem gaussian_mode (v u c ν : ℝ) (pure : 4*(v*u-c^2) = ν^2) :
    32*v^2 + 8*u^2 - 32*c^2 + 8*ν^2 = 2*((4*v-2*u)^2+8*ν^2) := by
  linear_combination 8*pure

/-- a,b are the sums of the positive and absolute negative eigenvalues of
the quadratic observable in covariance units. k is the number of modes. -/
theorem variance_floor {a b k ν trsq corr variance F : ℝ}
    (hF : F = a-b) (hv : variance = 2*trsq+corr)
    (hk : 0 < k) (hs : a^2+b^2 ≤ k*trsq)
    (hd : 2*k^2*ν^2 ≤ a*b) (hc : 8*k*ν^2 ≤ corr) :
    2*F^2 + 16*k^2*ν^2 ≤ k*variance := by
  rw [hF,hv]
  nlinarith [mul_le_mul_of_nonneg_left hc hk.le]

theorem normalized_cost {F P k ν variance : ℝ}
    (hp : 0 < P) (hk : 0 < k) (hn : 0 < ν) (hf : F < 0)
    (hv : 2*F^2 + 16*k^2*ν^2 ≤ k*variance) :
    1/(k*ν/P) + 8*(k*ν/P)/((-F)/P)^2 ≤ P/(2*ν)*variance/F^2 := by
  have h₀ : F ≠ 0 := ne_of_lt hf
  field_simp
  apply div_le_div_of_nonneg_right _ (sq_nonneg F)
  linarith

/-- x is the actual negative pressure fraction, z its largest value
consistent with the number of modes and fixed energy. -/
theorem go_to_edge {x y z : ℝ} (hy : 0 < y) (hx : 1/3 < x) (hxz : x ≤ z) :
    1/y + 8*y/(3*z-1)^2 ≤ 1/y + 8*y/(3*x-1)^2 := by
  have hh : 0 < 3*x-1 := by linarith
  exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hh.le (by linarith) 2)) _

theorem edge_identity {y z : ℝ} (hy : 0 < y) (hz : 1/3 < z)
    (he : y^2+z^2 = 1) :
    1/y + 8*y/(3*z-1)^2 = (3-z)^2/((3*z-1)^2*y) := by
  have hd : 0 < 3*z-1 := by linarith
  field_simp
  nlinarith

def cubic (z : ℝ) := -3*z^3 + 26*z^2 - 3*z - 16

theorem cubic_increasing {x y : ℝ} (hx : 1/3 ≤ x) (hy : y ≤ 1) (h : x < y) :
    cubic x < cubic y := by
  have h1 : 0 < 26*(y+x)-3*(y^2+y*x+x^2)-3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ x by linarith),
      mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y by linarith),
      mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ x by linarith)]
  unfold cubic
  nlinarith only [mul_pos (sub_pos.mpr h) h1]

theorem locate_root : ∃ z ∈ Icc (89525050384/10^11 : ℝ) (89525050386/10^11), cubic z = 0 := by
  have h : Continuous cubic := by unfold cubic; fun_prop
  exact intermediate_value_Icc (by norm_num : (89525050384/10^11 : ℝ) ≤ 89525050386/10^11)
    h.continuousOn (show 0 ∈ Icc _ _ by constructor <;> norm_num [cubic])

def sqCost (x : ℝ) := (3-x)^4 / ((3*x-1)^4 * (1-x^2))

theorem cost_deriv {x : ℝ} (hx : 1/3 < x) (hy : x < 1) :
    HasDerivAt sqCost (2*(3-x)^3*cubic x/((3*x-1)^5*(1-x^2)^2)) x := by
  have hp : 0 < 3*x-1 := by linarith
  have hq : 0 < 1-x^2 := by nlinarith
  have d : HasDerivAt (fun t : ℝ => 3*t-1) (3*1-0) x := by
    exact ((hasDerivAt_id' x).const_mul 3).sub (hasDerivAt_const x 1)
  have e : HasDerivAt (fun t : ℝ => 3-t) (0-1) x :=
    (hasDerivAt_const x 3).sub (hasDerivAt_id' x)
  have f := (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).pow 2)
  have hne : (3*x-1)^4 * (1-x^2) ≠ 0 := by positivity
  convert (e.pow 4).div ((d.pow 4).mul f) hne using 1
  · rfl
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  unfold cubic
  field_simp
  ring

theorem cost_min {a z : ℝ} (ha : 1/3 < a) (hb : a < 1) (hr : cubic a = 0)
    (hz : 1/3 < z) (ht : z < 1) : sqCost a ≤ sqCost z := by
  rcases le_total a z with h | h
  · have mon : MonotoneOn sqCost (Icc a z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a z)
      · exact fun x hx => (cost_deriv (ha.trans_le hx.1) (lt_of_le_of_lt hx.2 ht)).continuousAt.continuousWithinAt
      · intro x hx
        have hi : x ∈ Icc a z := interior_subset hx
        exact (cost_deriv (ha.trans_le hi.1) (lt_of_le_of_lt hi.2 ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        have h1 := ha.trans hx.1
        have h2 := hx.2.trans ht
        have cp : 0 < cubic x := hr ▸ cubic_increasing ha.le h2.le hx.1
        have m : 0 < 3-x := by linarith
        have n : 0 < 3*x-1 := by linarith
        rw [(cost_deriv h1 h2).deriv]
        positivity
    exact mon (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  · have mon : AntitoneOn sqCost (Icc z a) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc z a)
      · exact fun x hx => (cost_deriv (hz.trans_le hx.1) (lt_of_le_of_lt hx.2 hb)).continuousAt.continuousWithinAt
      · intro x hx
        have hi : x ∈ Icc z a := interior_subset hx
        exact (cost_deriv (hz.trans_le hi.1) (lt_of_le_of_lt hi.2 hb)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        have h1 := hz.trans hx.1
        have h2 := hx.2.trans hb
        have cn : cubic x < 0 := hr ▸ cubic_increasing h1.le hb.le hx.2
        have m : 0 < 3-x := by linarith
        have n : 0 < 3*x-1 := by linarith
        rw [(cost_deriv h1 h2).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) cn.le) (by positivity)
    exact mon (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

theorem certified_constant {z : ℝ}
    (hl : 89525050384/10^11 ≤ z) (hu : z ≤ 89525050386/10^11) :
    (349868/100000:ℝ)^2 < sqCost z ∧ sqCost z < (349869/100000:ℝ)^2 := by
  have lo : 0 < 3*z-1 := by linarith
  have hi : 0 < 1-z^2 := by nlinarith
  have hn : 0 < 3-z := by linarith
  let a : ℝ := 89525050384/10^11
  let b : ℝ := 89525050386/10^11
  have l : (3-b)^4 ≤ (3-z)^4 := pow_le_pow_left₀ (by unfold b; norm_num) (by unfold b; linarith) _
  have u : (3-z)^4 ≤ (3-a)^4 := pow_le_pow_left₀ hn.le (by unfold a; linarith) _
  have d1 : (3*a-1)^4*(1-b^2) ≤ (3*z-1)^4*(1-z^2) :=
    mul_le_mul (pow_le_pow_left₀ (by unfold a; norm_num) (by unfold a; linarith) _)
      (by unfold b; nlinarith) (by unfold b; norm_num) (by positivity)
  have d2 : (3*z-1)^4*(1-z^2) ≤ (3*b-1)^4*(1-a^2) :=
    mul_le_mul (pow_le_pow_left₀ lo.le (by unfold b; linarith) _)
      (by unfold a; nlinarith) hi.le (by positivity)
  unfold sqCost
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left d2 (by positivity))
    exact lt_of_lt_of_le (by unfold a b; norm_num) l
  · rw [div_lt_iff₀ (by positivity)]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left d1 (by positivity))
    exact lt_of_le_of_lt u (by unfold a b; norm_num)

/-- The dimensionless bound after normalizing by the total mode energy.
y = kν/P and x = −R/P. The operator argument supplies the two inequalities. -/
theorem cost_floor {x y cost : ℝ} (hx : 1/3 < x) (hy : 0 < y)
    (hu : x^2 + y^2 ≤ 1) (hv : 1/y + 8*y/(3*x-1)^2 ≤ cost) :
    349868/100000 < cost := by
  let z := Real.sqrt (1-y^2)
  have hz : z^2 = 1-y^2 := Real.sq_sqrt (by nlinarith)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hxz : x ≤ z := by nlinarith
  have hz1 : z < 1 := by nlinarith
  have hz2 := hx.trans_le hxz
  have hn : 0 < 3*z-1 := by linarith
  have hq := (go_to_edge hy hx hxz).trans hv
  rw [edge_identity hy hz2 (by linarith)] at hq
  obtain ⟨a, ⟨ha,hb⟩,hr⟩ := locate_root
  have hmin := cost_min (by linarith) (by linarith) hr hz2 hz1
  have hmin' := ((certified_constant ha hb).1).trans_le hmin
  have eq : sqCost z = ((3-z)^2/((3*z-1)^2*y))^2 := by
    unfold sqCost
    rw [div_pow,mul_pow,← pow_mul,← pow_mul,show 1-z^2=y^2 by linarith]
  rw [eq] at hmin'
  have pos : 0 ≤ (3-z)^2/((3*z-1)^2*y) := by positivity
  nlinarith only [hmin', pos, hq]

/-- Reconstruct the two pressure components from the total pressure
and its second derivative, for distinct frequencies. -/
theorem second_derivative (P r g dg w : ℝ) :
    w*(-w*r) - dg*P - g*(-g*r) = (g^2-w^2)*r-dg*P := by ring

theorem isolate (P Q r t g dg w v : ℝ) (hne : v^2 ≠ w^2) :
    (((g^2-w^2)*r-dg*P + ((g^2-v^2)*t-dg*Q)) + dg*(P+Q) -
      (g^2-v^2)*(r+t))/(v^2-w^2) = r := by
  apply (div_eq_iff (sub_ne_zero.mpr hne)).mpr
  ring

theorem energy_from_curvature (P r g dg w : ℝ) (hd : dg ≠ 0) :
    ((g^2-w^2)*r - ((g^2-w^2)*r-dg*P))/dg = P := by
  field_simp
  ring

theorem recover_sine (P s g w : ℝ) (hw : w ≠ 0) :
    (w*s-g*P+g*P)/w = s := by
  field_simp
  ring

theorem commuting_identity (X Y : ℝ) :
    (X^2+Y^2)^2 - (X^2-Y^2)^2 - (X*Y+Y*X)^2 = 0 := by ring

/-- Algebraic identity on an invariant common domain. The central
commutator c specializes to ±iν times the identity. -/
theorem quantum_identity {A : Type*} [Ring A] (X Y c : A)
    (h : Y*X = X*Y+c) (hx : c*X = X*c) (hy : c*Y = Y*c) :
    (X^2+Y^2)^2 - (X^2-Y^2)^2 - (X*Y+Y*X)^2 = 3*c^2 := by
  have h1 : X*Y*X*Y = X^2*Y^2 + X*Y*c := by
    rw [mul_assoc X Y X, h, mul_add, add_mul, mul_assoc X c, hy]
    noncomm_ring
  have h2 : Y*X^2 = X^2*Y+2*X*c := by
    rw [pow_two, ← mul_assoc, h, add_mul, hx, mul_assoc X Y X, h]
    noncomm_ring
  have h3 : Y^2*X^2 = X^2*Y^2 + 4*X*Y*c + 2*c^2 := by
    rw [pow_two Y, mul_assoc Y Y, h2, mul_add, ← mul_assoc Y (X^2), h2, add_mul,
        mul_assoc (2*X) c Y, hy]
    have h4 : Y*(2*X*c)=2*(X*Y+c)*c := by rw [← h]; noncomm_ring
    rw [h4]
    noncomm_ring
  have h4 : c*(X*Y) = X*Y*c := by rw [← mul_assoc,hx,mul_assoc,hy,mul_assoc]
  calc
    _ = 2*(X^2*Y^2+Y^2*X^2) - (4*(X*Y*X*Y)+2*(X*Y*c)+2*(c*(X*Y))+c^2) := by
      rw [h]
      noncomm_ring
    _ = _ := by rw [h1,h3,h4]; noncomm_ring

/-- Combines the spectral and uncertainty bounds with the optimum. -/
theorem energy_precision {P R k ν a b t corr variance : ℝ}
    (hp : 0 < P) (hk : 0 < k) (hn : 0 < ν)
    (ha : P+3*R < 0) (hF : P+3*R = a-b)
    (hu : R^2+(k*ν)^2 ≤ P^2)
    (hv : variance = 2*t+corr) (hs : a^2+b^2 ≤ k*t)
    (hd : 2*k^2*ν^2 ≤ a*b) (hc : 8*k*ν^2 ≤ corr) :
    349868/100000 < P/(2*ν)*variance/(P+3*R)^2 := by
  have bound := normalized_cost hp hk hn ha (variance_floor hF hv hk hs hd hc)
  have hx : 1/3 < -R/P := (lt_div_iff₀ hp).mpr (by linarith)
  have hy : 0 < k*ν/P := by positivity
  have cap : (-R/P)^2 + (k*ν/P)^2 ≤ 1 := by
    rw [div_pow,div_pow,neg_sq,← add_div,div_le_iff₀ (by positivity),one_mul]
    exact hu
  apply cost_floor hx hy cap
  rw [show 3*(-R/P)-1 = -(P+3*R)/P by field_simp; ring]
  exact bound

theorem squeeze_witness (P x ν : ℝ) (h : ν^2 = P^2 * (1-x^2)) :
    ((P*(1+x)/2)*(P*(1-x)/2) = ν^2/4) ∧
    (4*(P*(1-x)/2)-2*(P*(1+x)/2) = P*(1-3*x)) := by
  rw [h]
  constructor <;> ring

theorem finite_budget {k M V h P : ℝ} (hp : V*P ≥ k*(h*M))
    (hh : 0 < h) (hm : 0 < M) : k ≤ V*P/(h*M) :=
  (le_div_iff₀ (mul_pos hh hm)).mpr hp

theorem pressure_alignment {P R A e : ℝ} (hP : P ≤ 1+2*e)
    (hR : |R-(-A)| ≤ 9*e) (hA : 1+29*e < 3*A) :
    P+3*R < 0 := by linarith [(abs_le.mp hR).2]

theorem alignment_lost {P R A e : ℝ} (hP : 1-2*e ≤ P)
    (hR : |R-(-A)| ≤ 9*e) (hA : 3*A < 1-29*e) :
    0 < P+3*R := by linarith [(abs_le.mp hR).1]

/-! Even records and initial excitation energy (a separate channel argument).
The purification and trace-distance steps are analytic. -/
theorem vacuum_gap {v x o ε : ℝ} (h : v+x+o = 1) (he : 2*x+o ≤ ε) :
    1-ε+x ≤ v := by linarith

theorem overlap_cost {v w x y c : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hv : c+x ≤ v) (hw : c+y ≤ w) :
    c ≤ Real.sqrt (v*w) - Real.sqrt (x*y) := by
  have hv0 : 0 ≤ v := by linarith
  have hw0 : 0 ≤ w := by linarith
  have hxy : 2*Real.sqrt (x*y) ≤ x+y := by
    nlinarith [Real.sq_sqrt (mul_nonneg hx hy),sq_nonneg (x-y)]
  have h1 := mul_le_mul hv hw (by linarith) hv0
  have h2 := mul_le_mul_of_nonneg_left hxy hc
  have h3 : (c+Real.sqrt (x*y))^2 ≤ v*w := by
    nlinarith [Real.sq_sqrt (mul_nonneg hx hy)]
  rw [le_sub_iff_add_le]
  exact Real.le_sqrt_of_sq_le h3

theorem record_ceiling {D c ε : ℝ} (hc : 1-ε ≤ c) (he : ε ≤ 1)
    (hd : D^2+c^2 ≤ 1) : D^2 ≤ 2*ε-ε^2 := by nlinarith

theorem two_quanta (ε : ℝ) : (1-ε)^2+4*(1-ε/2)*(ε/2) = 1 := by ring

theorem rare_record {q u v ε : ℝ} (he : ε ≤ 1)
    (hs : q = 1-(u+v)/2) (h : (1-ε)^2 ≤ u*v) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    q ≤ ε := by nlinarith [sq_nonneg (u-v)]

end
end ClockSqueeze

#print axioms ClockSqueeze.determinant
#print axioms ClockSqueeze.invariant_derivative
#print axioms ClockSqueeze.angular_cap
#print axioms ClockSqueeze.acceleration_cost
#print axioms ClockSqueeze.classical_match
#print axioms ClockSqueeze.gaussian_mode
#print axioms ClockSqueeze.variance_floor
#print axioms ClockSqueeze.normalized_cost
#print axioms ClockSqueeze.go_to_edge
#print axioms ClockSqueeze.edge_identity
#print axioms ClockSqueeze.cubic_increasing
#print axioms ClockSqueeze.locate_root
#print axioms ClockSqueeze.cost_deriv
#print axioms ClockSqueeze.cost_min
#print axioms ClockSqueeze.certified_constant
#print axioms ClockSqueeze.cost_floor
#print axioms ClockSqueeze.second_derivative
#print axioms ClockSqueeze.isolate
#print axioms ClockSqueeze.energy_from_curvature
#print axioms ClockSqueeze.recover_sine
#print axioms ClockSqueeze.commuting_identity
#print axioms ClockSqueeze.quantum_identity
#print axioms ClockSqueeze.energy_precision
#print axioms ClockSqueeze.squeeze_witness
#print axioms ClockSqueeze.finite_budget
#print axioms ClockSqueeze.pressure_alignment
#print axioms ClockSqueeze.alignment_lost
#print axioms ClockSqueeze.vacuum_gap
#print axioms ClockSqueeze.overlap_cost
#print axioms ClockSqueeze.record_ceiling
#print axioms ClockSqueeze.two_quanta
#print axioms ClockSqueeze.rare_record
