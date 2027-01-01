import Mathlib

/-! First arrival of competing fronts in an expanding homogeneous patch.
See CLOCK_CONTEST.md. A Poisson proposal law and the clock metric are inputs. -/
namespace ClockContest
noncomputable section
open Real Filter Topology MeasureTheory

section Front
variable {V : Type*} [NormedAddCommGroup V]

/-- An earlier front that reaches a proposal site by its birth time
is at least as fast as that proposal at every destination. -/
theorem screened {t s : ℝ} {a b : V} (h : t + ‖b-a‖ ≤ s) (x : V) :
    t + ‖x-a‖ ≤ s + ‖x-b‖ := by
  have ht := dist_triangle x b a
  simp only [dist_eq_norm] at ht
  linarith

variable [NormedSpace ℝ V]

theorem radial {y : V} {D : ℝ} (hd : 0 ≤ D) (hy : 0 < ‖y‖) :
    ∃ x : V, ‖x‖ = D ∧ ‖x-y‖ = |D-‖y‖| := by
  refine ⟨(D/‖y‖) • y, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hd hy.le),
      div_mul_cancel₀ _ hy.ne']
  · have eq : (D/‖y‖) • y - y = (D/‖y‖ - 1) • y := by rw [sub_smul, one_smul]
    rw [eq, norm_smul, Real.norm_eq_abs]
    calc
      _ = |(D / ‖y‖ - 1) * ‖y‖| := by rw [abs_mul, abs_of_pos hy]
      _ = _ := by rw [sub_mul, div_mul_cancel₀ _ hy.ne', one_mul]

/-- Exactly which births can beat the founder somewhere in the closed ball? -/
theorem shell {s D : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ D) (y : V) :
    (∃ x : V, ‖x‖ ≤ D ∧ s + ‖x-y‖ < ‖x‖) ↔
      s < ‖y‖ ∧ ‖y‖ < 2*D-s := by
  constructor
  · rintro ⟨x,hx,win⟩
    have ha := norm_sub_norm_le x y
    have hb := norm_sub_norm_le y x
    rw [norm_sub_rev] at hb
    constructor <;> linarith
  · rintro ⟨h1,h2⟩
    obtain ⟨x,hx,he⟩ := radial hd (hs.trans_lt h1)
    refine ⟨x,hx.le,?_⟩
    rw [hx, he, ← lt_sub_iff_add_lt', abs_lt]
    constructor <;> linarith

theorem antipodes {s : ℝ} (hs : 0 ≤ s) (x y : V)
    (win : s + ‖x-y‖ < ‖x‖) : ¬ (s + ‖-x-y‖ < ‖-x‖) := by
  intro h
  have hh := dist_triangle x y (-x)
  simp only [dist_eq_norm] at hh
  rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2), norm_sub_rev y] at hh
  rw [norm_neg] at h
  linarith
end Front

/-- The extra volume relative to two disjoint tip cones factors through area. -/
theorem shell_slice (a s D : ℝ) :
    let d := a*(D-s)
    (4*π/3)*((a*(2*D-s))^3-(a*s)^3) =
      2*((4*π/3)*d^3) + 2*(4*π*(a*D)^2)*d := by
  dsimp
  ring

/-- In e-folds u, the physical radial limits in Hubble units are exp u ± 1. -/
theorem horizon_slice (p u : ℝ) :
    exp (-p*u) * ((exp u+1)^3-(exp u-1)^3) =
    2 * exp (-p*u) + 6 * exp (-(p-2)*u) := by
  rw [show -(p-2)*u = -p*u + (u+u) by ring, exp_add, exp_add u]
  ring

def exposure (C p N : ℝ) : ℝ := ∫ u in (0:ℝ)..N, C * exp (-p*u)

theorem exposure_eq {p : ℝ} (hp : p ≠ 0) (C N : ℝ) :
    exposure C p N = C * (1-exp (-p*N))/p := by
  let F := fun u : ℝ => -(C/p)*exp (-p*u)
  have hF (u : ℝ) : HasDerivAt F (C*exp (-p*u)) u := by
    have hd := (((hasDerivAt_id' u).const_mul (-p)).exp).const_mul (-(C/p))
    convert hd using 1
    field_simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := N) (fun u _ => hF u)
    (by exact (by fun_prop : Continuous (fun u : ℝ => C*exp (-p*u))).intervalIntegrable _ _)
  unfold exposure
  rw [h]
  simp only [F, mul_zero, exp_zero]
  ring

theorem exposure_limit {p : ℝ} (hp : 0 < p) (C : ℝ) :
    Tendsto (exposure C p) atTop (𝓝 (C/p)) := by
  have h : Tendsto (fun u : ℝ => exp (-p*u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_const_nhds.neg_mul_atTop (neg_neg_of_pos hp) tendsto_id)
  simp_rw [funext (exposure_eq hp.ne' C)]
  simpa using ((tendsto_const_nhds (x := C)).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub h)).div_const p

theorem exposure_nonneg {C N : ℝ} (hc : 0 ≤ C) (hn : 0 ≤ N) (p : ℝ) :
    0 ≤ exposure C p N :=
  intervalIntegral.integral_nonneg hn (fun _ _ => by positivity)

theorem exposure_lower {C N p : ℝ} (hc : 0 ≤ C) (hn : 0 ≤ N) (hp : p ≤ 0) :
    C * N ≤ exposure C p N := by
  have h : (∫ _ in (0:ℝ)..N, C) ≤ exposure C p N := by
    exact intervalIntegral.integral_mono_on hn intervalIntegrable_const
      ((by fun_prop : Continuous (fun u : ℝ => C*exp (-p*u))).intervalIntegrable _ _)
      (fun u hu => le_mul_of_one_le_right hc (one_le_exp_iff.mpr
        (mul_nonneg (neg_nonneg.mpr hp) hu.1)))
  simpa [mul_comm] using h

def total (C p N : ℝ) := 2 * exposure C p N + 6 * exposure C (p-2) N

theorem total_eq (C p N : ℝ) :
    total C p N =
      ∫ u in (0:ℝ)..N, C * exp (-p*u)*((exp u+1)^3-(exp u-1)^3) := by
  have hc (m q : ℝ) : Continuous (fun u : ℝ => m * (C * exp (-q*u))) := by fun_prop
  unfold total exposure
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hc 2 p).intervalIntegrable _ _)
      ((hc 6 (p-2)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro u _
  change 2*(C*exp (-p*u)) + 6*(C*exp (-(p-2)*u)) =
    C*exp (-p*u)*((exp u+1)^3-(exp u-1)^3)
  rw [mul_assoc, horizon_slice]
  ring

theorem point_limit {p : ℝ} (hp : 0 < p) (C : ℝ) :
    Tendsto (fun N => exp (-exposure C p N)) atTop (𝓝 (exp (-(C/p)))) :=
  Real.continuous_exp.continuousAt.tendsto.comp (exposure_limit hp C).neg

theorem all_limit {p : ℝ} (hp : 2 < p) (C : ℝ) :
    Tendsto (fun N => exp (-total C p N)) atTop
      (𝓝 (exp (-(2*(C/p)+6*(C/(p-2)))))) :=
  Real.continuous_exp.continuousAt.tendsto.comp (((exposure_limit (by linarith : 0 < p) C).const_mul 2).add
    ((exposure_limit (sub_pos.mpr hp) C).const_mul 6)).neg

theorem cap_limit {C p r : ℝ} (hc : 0 < C) (hp : p ≤ 2) (hr : 0 < r) :
    Tendsto (fun N => exp (-(r * total C p N))) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℝ => r * total C p N) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (0:ℝ), eventually_ge_atTop (b/(6*r*C))] with N hn hb
    rw [div_le_iff₀ (by positivity : 0 < 6*r*C)] at hb
    apply hb.trans
    unfold total
    have he := exposure_lower hc.le hn (sub_nonpos.mpr hp)
    have hg := exposure_nonneg hc.le hn p
    nlinarith [mul_le_mul_of_nonneg_left he hr.le, mul_nonneg hr.le hg]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)

theorem coexistence {p C : ℝ} (hc : 0 < C) (hp : 0 < p) (h2 : p ≤ 2) :
    (0 < exp (-(C/p))) ∧
    (Tendsto (fun N => exp (-exposure C p N)) atTop (𝓝 (exp (-(C/p))))) ∧
    ∀ r : ℝ, 0 < r → Tendsto (fun N => exp (-(r * total C p N))) atTop (𝓝 0) :=
  ⟨exp_pos _, point_limit hp C, fun _ h => cap_limit hc h2 h⟩

/-- Input the probability bound for each member of a countable basis
of open patches. The cap events need not be independent. -/
theorem no_open_patch {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (clean : ℕ → Set Ω) (r : ℕ → ℝ)
    {C p : ℝ} (hc : 0 < C) (hp : p ≤ 2) (hr : ∀ j, 0 < r j)
    (voidBound : ∀ j, ∀ N : ℝ, 0 ≤ N →
      μ.real (clean j) ≤ exp (-(r j * total C p N))) :
    μ (⋃ j, clean j) = 0 := by
  apply measure_iUnion_null
  intro j
  apply (measureReal_eq_zero_iff).mp
  refine le_antisymm ?_ measureReal_nonneg
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (cap_limit hc hp (hr j)) (eventually_ge_atTop 0 |>.mono (fun N h => voidBound j N h))

/-- Feed in the finite-union upper bound on the intensity. -/
theorem finite_panel {C p I : ℝ} (n : ℕ) (hI : I ≤ n*(C/p)) :
    0 < exp (-(n*(C/p))) ∧ exp (-(n*(C/p))) ≤ exp (-I) :=
  ⟨exp_pos _, exp_le_exp.mpr (neg_le_neg hI)⟩

/-- Comoving radius D on the free plateau, measured by L = 2 a★ H★ D.
The whole causal diamond has to fit, including rival origins. -/
theorem fits {a H D ρ : ℝ} (ha : 0 < a) (hh : 0 < H) :
    2*D < ρ ↔ 2*a*H*D < ρ*a*H := by
  have ht : 0 < a*H := by positivity
  rw [show 2*a*H*D = (2*D)*(a*H) by ring, mul_assoc ρ, mul_lt_mul_iff_left₀ ht]

def onePoly (L : ℝ) := L^2+6*L+15
def allPoly (L : ℝ) := 32*L^2+132*L+210

theorem ratio_bounds {L : ℝ} (h : 0 < L) :
    14 < allPoly L / onePoly L ∧ allPoly L / onePoly L < 32 := by
  have hh : 0 < onePoly L := by unfold onePoly; positivity
  rw [lt_div_iff₀ hh, div_lt_iff₀ hh]
  unfold onePoly allPoly
  constructor <;> nlinarith

theorem ratio_increases {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    allPoly x / onePoly x < allPoly y / onePoly y := by
  have hy : 0 < y := hx.trans_lt h
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < onePoly t := by unfold onePoly; positivity
  rw [div_lt_div_iff₀ (hp x hx) (hp y hy.le)]
  have hpos : 0 < (y-x)*(60*x*y+270*(x+y)+720) :=
    mul_pos (sub_pos.mpr h) (by positivity)
  unfold allPoly onePoly
  linarith

/-- Substitute v=L-u into the two weighted volumes. -/
theorem plateau_integrals (L : ℝ) :
    (∫ v in (0:ℝ)..L, (1+L-v)^2 * v^3) = L^4 * onePoly L / 60 ∧
    (∫ v in (0:ℝ)..L, (1+L-v)^2 * ((L+v)^3-(L-v)^3)) =
        L^4 * allPoly L / 60 := by
  let F := fun v : ℝ => (1+L)^2/4*v^4 - (2*(1+L)/5)*v^5 + (1/6)*v^6
  let G := fun v : ℝ => (1+L)^2/2*v^2 - (2*(1+L)/3)*v^3 + (1/4)*v^4
  have hf (v : ℝ) : HasDerivAt F ((1+L-v)^2*v^3) v := by
    have h := hasDerivAt_id' v
    convert ((((h.pow 4).const_mul ((1+L)^2/4)).sub
      ((h.pow 5).const_mul (2*(1+L)/5))).add ((h.pow 6).const_mul (1/6))) using 1
    push_cast
    ring
  have hg (v : ℝ) : HasDerivAt G ((1+L-v)^2*v) v := by
    have h := hasDerivAt_id' v
    convert ((((h.pow 2).const_mul ((1+L)^2/2)).sub
      ((h.pow 3).const_mul (2*(1+L)/3))).add ((h.pow 4).const_mul (1/4))) using 1
    push_cast
    ring
  have hball (v : ℝ) :
      HasDerivAt (fun u => 2*F u + 6*L^2*G u) ((1+L-v)^2*((L+v)^3-(L-v)^3)) v := by
    convert ((hf v).const_mul 2).add ((hg v).const_mul (6*L^2)) using 1
    ring
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hf v)
      ((by fun_prop : Continuous (fun v => (1+L-v)^2*v^3)).intervalIntegrable _ _)]
    unfold F onePoly
    ring
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hball v)
      ((by fun_prop : Continuous
        (fun v => (1+L-v)^2*((L+v)^3-(L-v)^3))).intervalIntegrable _ _)]
    unfold F G allPoly
    ring

/-- In d=n+1 spatial dimensions, a shell of fixed physical thickness
around radius a grows like a^n. This uses only the radial volume powers. -/
theorem dimension_cost {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    2*a^n ≤ (a+1)^(n+1) - (a-1)^(n+1) ∧
    (a+1)^(n+1) - (a-1)^(n+1) ≤ 2*((n:ℝ)+1)*(a+1)^n := by
  have h0 : 0 ≤ a := by linarith
  have hm : 0 ≤ a-1 := by linarith
  have hl : 0 ≤ a+1 := by linarith
  induction n with
  | zero => norm_num
  | succ n ih =>
    have eq : (a+1)^(n+1+1)-(a-1)^(n+1+1) =
        2*(a+1)^(n+1)+(a-1)*((a+1)^(n+1)-(a-1)^(n+1)) := by
      rw [pow_succ _ (n+1), pow_succ (a-1) (n+1)]
      ring
    rw [eq, Nat.cast_succ]
    constructor
    · have h := mul_nonneg hm ((by positivity : 0 ≤ 2*a^n).trans ih.1)
      linarith [pow_le_pow_left₀ h0 (by linarith : a ≤ a+1) (n+1)]
    · have h := mul_le_mul_of_nonneg_left ih.2 hm
      have k := mul_le_mul_of_nonneg_right (by linarith : a-1 ≤ a+1)
        (by positivity : 0 ≤ 2*((n:ℝ)+1)*(a+1)^n)
      rw [pow_succ (a+1) n] at h ⊢
      linarith

end
end ClockContest
#print axioms ClockContest.screened
#print axioms ClockContest.radial
#print axioms ClockContest.shell
#print axioms ClockContest.antipodes
#print axioms ClockContest.shell_slice
#print axioms ClockContest.horizon_slice
#print axioms ClockContest.exposure_eq
#print axioms ClockContest.exposure_limit
#print axioms ClockContest.exposure_nonneg
#print axioms ClockContest.exposure_lower
#print axioms ClockContest.total_eq
#print axioms ClockContest.point_limit
#print axioms ClockContest.all_limit
#print axioms ClockContest.cap_limit
#print axioms ClockContest.coexistence
#print axioms ClockContest.no_open_patch
#print axioms ClockContest.finite_panel
#print axioms ClockContest.fits
#print axioms ClockContest.ratio_bounds
#print axioms ClockContest.ratio_increases
#print axioms ClockContest.plateau_integrals
#print axioms ClockContest.dimension_cost
