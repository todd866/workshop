import Mathlib

/-! The homogeneous rotating scalar and its tensor-wave response.
The stress conventions, state domains and physical hypotheses are in
CLOCK_STEALTH.md. All identities here are local or finite-dimensional. -/
namespace ClockStealth
noncomputable section

def c (ξ : ℝ) := 3*ξ-1/2
def g (u : ℝ) := 2+u-u^2
def β (ξ u : ℝ) := 1/2+2*c ξ*u
def energy (ξ u K D X : ℝ) := K + β ξ u*D + c ξ*g u*X
def pressure (ξ u K D X : ℝ) := energy ξ u K D X - 4*ξ*(K+D/2)

/-- X is q² and D is q⋅dq/dy, including the orientation sign. -/
theorem density_formula (ξ u X D P w : ℝ) (hw : w^2 = 12*ξ-9/4) :
    (P+2*(1/2-u)*D+(1/2-u)^2*X)/2 + 3*ξ*u^2*X +
      3*ξ*u*((1-2*u)*X+2*D) = energy ξ u ((P-w^2*X)/2) D X := by
  rw [hw]
  unfold energy β c g
  ring

theorem trace_formula (ξ u K D X : ℝ) :
    3*pressure ξ u K D X - energy ξ u K D X =
      (6*ξ-1)*(g u*X-(1-2*u)*D-2*K) := by
  unfold pressure energy β c
  ring

theorem circle (ξ u X : ℝ) :
    energy ξ u 0 0 X = c ξ*g u*X ∧ pressure ξ u 0 0 X = c ξ*g u*X := by
  simp [pressure,energy]

theorem mix (a A B τ u : ℝ) (ha : a*τ = A*τ^3+B) (ht : τ ≠ 0)
    (hu : u*(a*τ) = 2*A*τ^3-B) :
    g u*a^2 = 9*A*B*τ := by
  apply mul_right_cancel₀ (pow_ne_zero 2 ht)
  calc
    _ = 2*(a*τ)^2+(u*(a*τ))*(a*τ)-(u*(a*τ))^2 := by unfold g; ring
    _ = _ := by rw [hu,ha]; ring

theorem stress_branch (A B τ u a : ℝ) (ht : τ ≠ 0)
    (ha : a*τ = A*τ^3+B) (hu : u*(a*τ) = 2*A*τ^3-B)
    (hg : g u = 0) : A = 0 ∨ B = 0 := by
  have h := mix a A B τ u ha ht hu
  rw [hg,zero_mul] at h
  rcases mul_eq_zero.mp h.symm with h'|h'
  · rcases mul_eq_zero.mp h' with h''|h''
    · exact Or.inl ((mul_eq_zero.mp h'').resolve_left (by norm_num))
    · exact Or.inr h''
  · exact False.elim (ht h')

theorem stealth_identity (ξ u X K D : ℝ) (hξ : 3/16 < ξ)
    (he : energy ξ u K D X = 0) (hp : pressure ξ u K D X = 0) :
    K + D/2 = 0 := by
  unfold pressure at hp
  rw [he,zero_sub,neg_eq_zero] at hp
  exact (mul_eq_zero.mp hp).resolve_left (by linarith)

open Set
/-- Simultaneous vanishing throughout an open interval forces circular
quadratures. The derivative of D with respect to y is 2K. -/
theorem stealth_interval (I : Set ℝ) (hI : IsOpen I) (K D X u : ℝ → ℝ)
    (ξ w : ℝ) (hξ : 3/16 < ξ)
    (hK : ∀ t ∈ I, HasDerivAt K (-2*w^2*D t) t)
    (hD : ∀ t ∈ I, HasDerivAt D (2*K t) t)
    (he : ∀ t ∈ I, energy ξ (u t) (K t) (D t) (X t) = 0)
    (hp : ∀ t ∈ I, pressure ξ (u t) (K t) (D t) (X t) = 0)
    (t : ℝ) (ht : t ∈ I) (hx : 0 < X t) :
    K t = 0 ∧ D t = 0 ∧ g (u t) = 0 := by
  have h : ∀ s ∈ I, K s + D s/2 = 0 := fun s hs =>
    stealth_identity ξ _ _ _ _ hξ (he s hs) (hp s hs)
  have hh : (fun s => K s + D s/2) =ᶠ[nhds t] fun _ => (0:ℝ) :=
    Filter.eventuallyEq_of_mem (hI.mem_nhds ht) h
  have hd : HasDerivAt (fun s => K s + D s/2) (-2*w^2*D t + 2*K t/2) t :=
    (hK t ht).add ((hD t ht).div_const 2)
  have hv := (hd.congr_of_eventuallyEq hh.symm).unique (hasDerivAt_const t (0:ℝ))
  have dz : D t = 0 := by
    have hz : (2*w^2+1/2)*D t = 0 := by linarith [h t ht]
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)
  have kz : K t = 0 := by linarith [h t ht]
  have h0 := he t ht
  rw [kz,dz,(circle _ _ _).1] at h0
  have hc : 0 < c ξ := by unfold c; linarith
  exact ⟨kz,dz,(mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hx.ne')).resolve_left hc.ne'⟩

/-- One real field cannot trace a nonzero circle. -/
theorem one_component (q p w : ℝ) (hw : 0 < w)
    (hK : p^2 = w^2*q^2) (hD : q*p = 0) : q = 0 := by
  rcases mul_eq_zero.mp hD with h|h
  · exact h
  by_contra hq
  rw [h] at hK
  nlinarith [mul_pos (sq_pos_of_pos hw) (sq_pos_of_ne_zero hq)]

/-- F''+2ℋF'=0 leaves a negative square in the tensor pump. -/
theorem tensor_pump (V H L M : ℝ) (h : M+2*H*L = 0) :
    V + H*L + M/2 - L^2/4 = V - L^2/4 := by linarith

/-- Local dimensionless jets z=τL, d=τ²L', e=τ³L'', L=F'/F.
a''/a=2/τ². -/
theorem tensor_jets (u z d e : ℝ) (hd : d = -2*u*z-z^2)
    (he : e = -2*(2-u^2)*z-2*u*d-2*z*d) :
    12 - (d^2+z*e)/2 - 3*(2-z^2/4)^2 =
      5*(1-u^2)*z^2 - 5*u*z^3 - 27*z^4/16 := by
  rw [he,hd]
  ring

def defect (u z : ℝ) := 5*(1-u^2)*z^2 - 5*u*z^3 - 27*z^4/16

theorem dust_defect (z : ℝ) (hz : 0 < z) : defect 2 z < 0 := by
  unfold defect
  have : 0 < 15*z^2 + 10*z^3 + 27*z^4/16 := by positivity
  linarith

theorem de_sitter_defect (z : ℝ) (hz : z < 0) : defect (-1) z < 0 := by
  unfold defect
  have hn : 0 < -z := by linarith
  have : 0 < 5*(-z)^3 + 27*(-z)^4/16 := by positivity
  linarith

theorem tail_slope (v v'' deriv : ℝ)
    (h : v''/6 - v*(v/2) + 4*deriv = 0)
    (hd : v'' - 3*v^2 < 0) :
    deriv = -(v''-3*v^2)/24 ∧ 0 < deriv := by constructor <;> linarith

theorem planck_change (x y : ℝ) (hx : 0 < x) (hy : x < y) :
    (1-(3*y)^2/8) < (1-(3*x)^2/8) := by nlinarith

theorem calibrated_deficit (f h : ℝ) (hf : 0 < f) (hh : 0 < h) :
    1-((3*h/f)^2)/8 < 1 := by
  have : 0 < (3*h/f)^2/8 := by positivity
  linarith

/-- In the dust solution the Planck deficit from a classical rotating
carrier scales as the inverse of proper age. -/
theorem dust_planck (A τ ξ C : ℝ) (hA : 0 < A) (ht : 0 < τ) :
    ξ*(τ*C^2/(A*τ^2)^2) = ξ*C^2/(3*A*(A*τ^3/3)) := by
  field_simp

/-- The wedge coefficient for the two stress quadratures in dust. -/
theorem determinant (ξ : ℝ) :
    (β ξ 2 - 2*ξ) - (1-4*ξ)*β ξ 2 = 16*ξ*c ξ := by
  unfold β c
  ring

theorem commutator {A : Type*} [Ring A] [Algebra ℝ A] (K D : A) (ξ : ℝ) :
    let E := K + β ξ 2 • D
    let P := (1-4*ξ) • K + (β ξ 2 - 2*ξ) • D
    E*P - P*E = (16*ξ*c ξ) • (K*D - D*K) := by
  have h (a b d : ℝ) :
      (K + a • D) * (b • K + d • D) - (b • K + d • D) * (K + a • D) =
        (d-b*a) • (K*D-D*K) := by
    simp only [add_mul,mul_add,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
      smul_add,smul_sub,sub_smul,smul_smul]
    rw [mul_comm a b, mul_comm a d]
    abel
  dsimp only
  rw [← determinant]
  exact h _ _ _

open scoped InnerProductSpace

/-- Apply to the two centred stress vectors on a common state. -/
theorem gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) (m : ℝ) (hi : (⟪x,y⟫_ℂ).im = -m) :
    m^2 ≤ ‖x‖^2 * ‖y‖^2 - (⟪x,y⟫_ℂ).re^2 := by
  have h : ‖⟪x,y⟫_ℂ‖ ≤ ‖x‖*‖y‖ := norm_inner_le_norm x y
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Complex.sq_norm,mul_pow,Complex.normSq_apply,hi] at h2
  nlinarith

theorem gram_positive (ξ h e : ℝ) (hξ : 3/16 < ξ) (hh : 0 < h) (he : 0 < e) :
    0 < (16*h*ξ*c ξ*e)^2 := by
  have hc : 0 < c ξ := by unfold c; linarith
  have ht : 0 < ξ := by linarith
  positivity

/-- A single occupied helicity saturates the determinant. Its covariance
is computed in the note using circular ladder operators. -/
theorem sharp (w k ξ : ℝ) (hw : w^2 = 12*ξ-9/4) :
    let b := β ξ 2
    let e := w^2 + b^2
    let v := (1-4*ξ)^2*w^2 + (b-2*ξ)^2
    let u := (1-4*ξ)*w^2 + b*(b-2*ξ)
    (k*e)*(k*v)-(k*u)^2 = (16*k*w*ξ*c ξ)^2 ∧ u = e/2 ∧ e = 48*ξ*c ξ := by
  dsimp only
  unfold β c
  refine ⟨by ring,?_,?_⟩ <;> rw [hw] <;> ring

/-- In the homogeneous model, relate the state-dependent bound to
the size of the nonminimal coupling term. -/
theorem physical_scale (ξ h E V a t w : ℝ) (hv : 0 < V) (ha : 0 < a)
    (ht : 0 < t) (hw : 0 < w) :
    16*h*ξ*c ξ*E/(V*a^4*t)^2 =
      16*h*c ξ*w^2*(ξ*t*E/(a^2*V*w^2))/((V*a^3)*(a*t)^3) := by
  field_simp

/-- The clock cannot keep both propagation laws distance-independent
at a positive-radius event of an interval with zero homogeneous stress.
f is the fractional reduction of the tensor kinetic coefficient. -/
theorem joint_obstruction (I : Set ℝ) (hI : IsOpen I) (K D X u : ℝ → ℝ)
    (ξ w : ℝ) (hξ : 3/16 < ξ)
    (hK : ∀ t ∈ I, HasDerivAt K (-2*w^2*D t) t)
    (hD : ∀ t ∈ I, HasDerivAt D (2*K t) t)
    (he : ∀ t ∈ I, energy ξ (u t) (K t) (D t) (X t) = 0)
    (hp : ∀ t ∈ I, pressure ξ (u t) (K t) (D t) (X t) = 0)
    (t : ℝ) (ht : t ∈ I) (hx : 0 < X t)
    (f z d e : ℝ) (hf : 0 < f) (hf' : f < 1)
    (hz : z = (2*u t-1)*f/(1-f))
    (hd : d = -2*u t*z-z^2)
    (he' : e = -2*(2-(u t)^2)*z-2*u t*d-2*z*d) :
    12 - (d^2+z*e)/2 - 3*(2-z^2/4)^2 < 0 := by
  obtain ⟨_,_,hg⟩ := stealth_interval I hI K D X u ξ w hξ hK hD he hp t ht hx
  have hb : (u t-2)*(u t+1) = 0 := by unfold g at hg; linarith
  rw [tensor_jets _ _ _ _ hd he']
  change defect (u t) z < 0
  have h1 : 0 < 1-f := by linarith
  rcases mul_eq_zero.mp hb with h|h
  · have h2 : u t = 2 := by linarith
    rw [h2] at hz ⊢
    apply dust_defect
    rw [hz]
    exact div_pos (by nlinarith) h1
  · have h2 : u t = -1 := by linarith
    rw [h2] at hz ⊢
    apply de_sitter_defect
    rw [hz]
    exact div_neg_of_neg_of_pos (by nlinarith) h1

/-- Recover the fractional reduction using only the ratio of the
canonical tensor and scalar potentials on either pure branch. -/
theorem inverse_ratio (f : ℝ) (hf : 0 < f) (hf' : f < 1) :
    let ratio := 1-(3*f/(1-f))^2/8
    let k := √(8*(1-ratio))
    k/(3+k) = f := by
  dsimp only
  have h : 0 < 1-f := by linarith
  have h1 : 0 < 3*f/(1-f) := by positivity
  rw [show 8*(1-(1-(3*f/(1-f))^2/8)) = (3*f/(1-f))^2 by ring, Real.sqrt_sq h1.le]
  rw [div_eq_iff (by positivity)]
  field_simp
  ring

theorem helicity_ratio (n m : ℝ) (hn : 0 ≤ n) (hm : 0 ≤ m) :
    1 ≤ ((1+n+m+2*n*m)/(1+n+m))^2 ∧
    (((1+n+m+2*n*m)/(1+n+m))^2 = 1 ↔ n = 0 ∨ m = 0) := by
  have h : 0 < 1+n+m := by positivity
  have h1 : 1 ≤ (1+n+m+2*n*m)/(1+n+m) := by
    rw [le_div_iff₀ h]
    nlinarith
  refine ⟨by nlinarith,?_⟩
  constructor
  · intro he
    have hv : (1+n+m+2*n*m)/(1+n+m) = 1 := by nlinarith
    rw [div_eq_iff h.ne'] at hv
    exact mul_eq_zero.mp (show n*m = 0 by linarith)
  · rintro (rfl|rfl) <;> field_simp <;> ring

end
end ClockStealth

#print axioms ClockStealth.density_formula
#print axioms ClockStealth.trace_formula
#print axioms ClockStealth.circle
#print axioms ClockStealth.mix
#print axioms ClockStealth.stress_branch
#print axioms ClockStealth.stealth_identity
#print axioms ClockStealth.stealth_interval
#print axioms ClockStealth.one_component
#print axioms ClockStealth.tensor_pump
#print axioms ClockStealth.tensor_jets
#print axioms ClockStealth.dust_defect
#print axioms ClockStealth.de_sitter_defect
#print axioms ClockStealth.tail_slope
#print axioms ClockStealth.planck_change
#print axioms ClockStealth.calibrated_deficit
#print axioms ClockStealth.dust_planck
#print axioms ClockStealth.determinant
#print axioms ClockStealth.commutator
#print axioms ClockStealth.gram
#print axioms ClockStealth.gram_positive
#print axioms ClockStealth.sharp
#print axioms ClockStealth.physical_scale
#print axioms ClockStealth.joint_obstruction
#print axioms ClockStealth.inverse_ratio
#print axioms ClockStealth.helicity_ratio
