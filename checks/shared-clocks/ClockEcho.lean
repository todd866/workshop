import ClockQuench

/-! Clock and echo reconstruction in static two-dimensional spacetime.
See CLOCK_ECHO.md. All field, metric and probe assumptions are explicit there. -/
namespace ClockEcho
noncomputable section

def gain (E p : ℝ) : ℝ := p / (2*E-p)
def flux (h a b : ℝ) : ℝ := (1+h)*b + (h^2-1)*a^2/2
def drift (a b c S : ℝ) : ℝ := c - 3*a*b + a^3 + 2*a*S
def curvature (E p b : ℝ) : ℝ := 2*b/(p*(p-E))

/-- p = dτ/du, h = dv/du. The metric coefficient and conserved
Killing energy determine the echo gain. -/
theorem gain_from_metric (p h F E : ℝ) (hp : 0 < p) (ht : 0 < F)
    (hn : p^2 = F*h) (he : 2*p*E = F*(1+h)) :
    0 < 2*E-p ∧ h = gain E p ∧ F = p*(2*E-p) := by
  have hf : F = p*(2*E-p) := by linarith
  have hd : 0 < 2*E-p := by nlinarith
  refine ⟨hd, ?_, hf⟩
  unfold gain
  apply (eq_div_iff hd.ne').mpr
  apply mul_left_cancel₀ hp.ne'
  rw [hf] at hn
  linarith

/-- The radial coordinate is chosen so dr = F dx. -/
theorem radial_rate (E p : ℝ) (h : 0 < 2*E-p) :
    p*(2*E-p) * (gain E p - 1)/2 = p*(p-E) := by
  unfold gain
  field_simp
  ring

/-- Chain rule for F(r(u)) along a geodesic. -/
theorem metric_gradient (E u : ℝ) (p r F : ℝ → ℝ) (a d : ℝ)
    (hp : 0 < p u) (hm : p u < E)
    (ht : HasDerivAt p (p u * a) u)
    (hr : HasDerivAt r (p u * (p u - E)) u)
    (hf : HasDerivAt F d (r u))
    (he : (F ∘ r) =ᶠ[nhds u] (fun s => p s * (2*E - p s))) :
    d = -2*a := by
  have h := (hf.comp u hr).unique ((ht.mul (ht.const_sub (2*E))).congr_of_eventuallyEq he)
  apply mul_right_cancel₀ (mul_ne_zero hp.ne' (sub_ne_zero.mpr hm.ne))
  linarith

theorem metric_curvature (E u : ℝ) (p r F' a : ℝ → ℝ) (b R : ℝ)
    (hp : 0 < p u) (hm : p u < E)
    (hr : HasDerivAt r (p u * (p u - E)) u)
    (hf : HasDerivAt F' (-R) (r u)) (ha : HasDerivAt a b u)
    (he : (F' ∘ r) =ᶠ[nhds u] (fun s => -2 * a s)) :
    R = curvature E (p u) b := by
  have h := (hf.comp u hr).unique ((ha.const_mul (-2)).congr_of_eventuallyEq he)
  apply (eq_div_iff (mul_ne_zero hp.ne' (sub_ne_zero.mpr hm.ne))).mpr
  linarith

/-- A geodesic ties the outgoing logarithmic derivative to the clock. -/
theorem gain_deriv (E u : ℝ) (p : ℝ → ℝ) (a : ℝ)
    (hd : 0 < 2*E-p u) (hp : HasDerivAt p (p u*a) u) :
    HasDerivAt (fun s => gain E (p s)) (gain E (p u)*(1+gain E (p u))*a) u := by
  unfold gain
  convert hp.div (hp.const_sub (2*E)) hd.ne' using 1
  field_simp
  ring

theorem echo_schwarzian (h a : ℝ → ℝ) (u b : ℝ)
    (hh : HasDerivAt h (h u*(1+h u)*a u) u)
    (ha : HasDerivAt a b u) :
    HasDerivAt (fun s => (1+h s)*a s)
      (flux (h u) (a u) b + ((1+h u)*a u)^2/2) u := by
  convert ((hh.const_add 1).mul ha) using 1
  unfold flux
  ring

/-- A changing Schwarzian determines the gain from clock derivatives. -/
theorem schwarzian_deriv (h a b : ℝ → ℝ) (u c : ℝ)
    (hh : HasDerivAt h (h u*(1+h u)*a u) u)
    (ha : HasDerivAt a (b u) u) (hb : HasDerivAt b c u) :
    HasDerivAt (fun s => flux (h s) (a s) (b s))
      ((1+h u)*drift (a u) (b u) c (flux (h u) (a u) (b u))) u := by
  convert (((hh.const_add 1).mul hb).add
    ((((hh.pow 2).sub_const 1).mul (ha.pow 2)).div_const 2)) using 1
  · rfl
  · simp only [Pi.pow_apply, drift, flux]
    ring

theorem unique_energy (p E G D slope : ℝ) (hp : 0 < p)
    (he : 0 < 2*E-p) (hg : 0 < 2*G-p) (hs : slope ≠ 0)
    (ha : slope = (1+gain E p)*D) (hb : slope = (1+gain G p)*D) :
    E = G := by
  have hd : D ≠ 0 := by intro h; rw [h, mul_zero] at ha; exact hs ha
  have hh := add_left_cancel (mul_right_cancel₀ hd (ha.symm.trans hb))
  unfold gain at hh
  have ht := (div_eq_div_iff he.ne' hg.ne').mp hh
  apply mul_left_cancel₀ hp.ne'
  linarith

theorem shared_flux (h k a b : ℝ) (hd : h ≠ k) (he : flux h a b = flux k a b) :
    2*b = -(h+k)*a^2 ∧ flux h a b = -(1+h)*(1+k)*a^2/2 := by
  unfold flux at *
  have h1 : 2*b = -(h+k)*a^2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
    linarith
  exact ⟨h1, by linear_combination (1+h)/2 * h1⟩

theorem at_most_two (h k j a b : ℝ) (ha : a ≠ 0) (hd : h ≠ k)
    (he : flux h a b = flux k a b) (hf : flux h a b = flux j a b) :
    j = h ∨ j = k := by
  by_cases h1 : h = j
  · exact Or.inl h1.symm
  have eq := (shared_flux h k a b hd he).1.symm.trans (shared_flux h j a b h1 hf).1
  have hh := mul_right_cancel₀ (pow_ne_zero 2 ha) eq
  right
  linarith

/-- Horizon coordinates. Set w'=−w with 0<w≤1/64, and pick
(c,d) = (8,−1) or (4,1) for the two mirrors. -/
def clock (w : ℝ) := 16*w/(1+6*w+w^2)
def rate (w : ℝ) := (w^2-1)/(1+6*w+w^2)
def slope (w : ℝ) := -clock w * (3-clock w)/8
def ray (c d w : ℝ) := -c*w/(1+d*w)
def echo (c d w : ℝ) := c*w/(1+d*w)^2

theorem clock_deriv (w : ℝ → ℝ) (u : ℝ) (hw : 0 < w u)
    (hd : HasDerivAt w (-w u) u) :
    HasDerivAt (fun s => clock (w s)) (clock (w u)*rate (w u)) u := by
  have hn : 0 < 1+6*w u+(w u)^2 := by positivity
  unfold clock rate
  convert (hd.const_mul 16).div (((hd.const_mul 6).const_add 1).add (hd.pow 2)) hn.ne' using 1
  simp only [Pi.pow_apply, Pi.add_apply]
  field_simp
  ring

theorem rate_deriv (w : ℝ → ℝ) (u : ℝ) (hw : 0 < w u)
    (hd : HasDerivAt w (-w u) u) :
    HasDerivAt (fun s => rate (w s)) (slope (w u)) u := by
  have hn : 0 < 1+6*w u+(w u)^2 := by positivity
  unfold rate slope clock
  convert ((hd.pow 2).sub_const 1).div
    (((hd.const_mul 6).const_add 1).add (hd.pow 2)) hn.ne' using 1
  simp only [Pi.pow_apply, Pi.add_apply]
  field_simp
  ring

theorem ray_deriv (w : ℝ → ℝ) (u c d : ℝ) (hn : 0 < 1+d*w u)
    (hd : HasDerivAt w (-w u) u) :
    HasDerivAt (fun s => ray c d (w s)) (echo c d (w u)) u := by
  unfold ray echo
  convert (hd.const_mul (-c)).div ((hd.const_mul d).const_add 1) hn.ne' using 1
  ring

theorem two_gains (w : ℝ) (hw : 0 < w) (hb : w ≤ 1/64) :
    0 < clock w ∧ clock w < 1 ∧
    gain 1 (clock w) = echo 8 (-1) w ∧ gain 2 (clock w) = echo 4 1 w := by
  have hu : 0 < 1+6*w+w^2 := by positivity
  have hp : clock w < 1 := by
    unfold clock
    rw [div_lt_iff₀ hu]
    nlinarith
  have hd : 0 < 1 + -1*w := by linarith
  have hd' : 0 < 1 + 1*w := by positivity
  refine ⟨by unfold clock; positivity, hp, ?_, ?_⟩
  all_goals
    unfold gain echo
    rw [div_eq_div_iff (by linarith) (by first | exact pow_ne_zero 2 hd.ne' | exact pow_ne_zero 2 hd'.ne')]
    unfold clock
    field_simp
    ring

theorem identical_flux (w : ℝ) (hw : 0 < w) (hb : w ≤ 1/64) :
    flux (gain 1 (clock w)) (rate w) (slope w) = -1/2 ∧
    flux (gain 2 (clock w)) (rate w) (slope w) = -1/2 := by
  have hh := two_gains w hw hb
  have hu : 0 < 1+6*w+w^2 := by positivity
  have h3 : 0 < 2-clock w := by linarith [hh.2.1]
  have h4 : 0 < 4-clock w := by linarith [hh.2.1]
  have hs : rate w ^ 2 = (2-clock w)*(4-clock w)/8 := by
    unfold rate clock
    field_simp
    ring
  unfold flux slope gain
  rw [hs, show (2:ℝ)*2 = 4 by norm_num, mul_one]
  constructor <;> field_simp [h3.ne', h4.ne'] <;> ring

theorem geometry_differs (p : ℝ) (hp : 0 < p) (hb : p < 1) :
    curvature 1 p (-p * (3-p)/8) = (3-p)/(4*(1-p)) ∧
    curvature 2 p (-p * (3-p)/8) = (3-p)/(4*(2-p)) ∧
    (3-p)/(4*(2-p)) < (3-p)/(4*(1-p)) := by
  have ha : 0 < 1-p := by linarith
  have hh : 0 < 2-p := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold curvature
    rw [show p - 1 = -(1-p) by ring]
    field_simp
    ring
  · unfold curvature
    rw [show p - 2 = -(2-p) by ring]
    field_simp
    ring
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- The free outgoing derivative field sees the same two-point function
on both geometries. The pair x,y represents exp(−u) at two different events. -/
theorem kernel (c d x y : ℝ) (hc : 0 < c) (hx : 0 < 1+d*x)
    (hy : 0 < 1+d*y) (hn : x ≠ y) :
    echo c d x * echo c d y / (ray c d x - ray c d y)^2 =
    x*y / (x-y)^2 := by
  have hr : ray c d x - ray c d y = -c*(x-y)/((1+d*x)*(1+d*y)) := by
    unfold ray
    rw [div_sub_div _ _ hx.ne' hy.ne']
    ring
  rw [hr]
  unfold echo
  have hh := sub_ne_zero.mpr hn
  have hz := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc.ne') hh) (mul_ne_zero hx.ne' hy.ne')
  rw [div_eq_div_iff (pow_ne_zero 2 hz) (pow_ne_zero 2 hh), div_mul_div_comm, div_pow,
    mul_pow (1+d*x), div_mul_eq_mul_div, mul_div_assoc']
  ring

theorem echo_breaks_tie (p : ℝ) (hp : 0 < p) (hb : p < 1) :
    gain 2 p < gain 1 p := by
  unfold gain
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- Radial infall from rest at infinity. z = sqrt(2M/r), M=1. -/
def fallS (z : ℝ) := -z^7*(4-3*z^2)/(8*(1+z)^2)

theorem schwarzschild_flux (z : ℝ) (hz : 0 < z) :
    flux (gain 1 (1-z)) (-(z^4)/4) (-(1-z)*z^7/4) = fallS z := by
  unfold flux gain fallS
  rw [show 2*1-(1-z) = 1+z by ring]
  field_simp
  ring

theorem schwarzschild_drift (z : ℝ → ℝ) (u : ℝ) (hz : 0 < z u)
    (hd : HasDerivAt z ((1-z u)*z u^4/4) u) :
    HasDerivAt (fun s => fallS (z s))
      (-((1-z u)^2)*z u^10*(21*z u^2+48*z u+28)/(32*(1+z u)^3)) u := by
  have hn : 0 < 8*(1+z u)^2 := by positivity
  unfold fallS
  convert (((hd.pow 7).neg.mul (((hd.pow 2).const_mul 3).const_sub 4)).div
    (((hd.const_add 1).pow 2).const_mul 8) hn.ne') using 1
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]
  field_simp
  ring

theorem fall_identifiable (z : ℝ) (hz : 0 < z) (hb : z < 1) :
    -((1-z)^2)*z^10*(21*z^2+48*z+28)/(32*(1+z)^3) < 0 := by
  have hi : 0 < 1-z := by linarith
  rw [neg_mul, neg_mul, neg_div]
  exact neg_lt_zero.mpr (by positivity)

open ClockQuench

/-- For a receding accelerated flat mirror the return gain is the
square of the one-way rate. The total echo budget is finite. -/
theorem rocket_deriv (s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt rocket (-accel*(rocket s)^2) s := by
  have ha : 0 < accel := by norm_num [accel]
  have hn : 0 < 10+accel*s := by positivity
  unfold rocket
  convert (((hasDerivAt_id' s).const_mul accel).const_add 10).inv hn.ne' using 1
  · funext t
    simp [one_div]
  · field_simp

theorem rocket_echo_budget (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, rocket s ^ 2) ≤ 400/6561 := by
  have ha : 0 < accel := by norm_num [accel]
  have hu : ∀ s ∈ Set.uIcc 0 t, 0 ≤ s := by
    rw [Set.uIcc_of_le ht]
    exact fun _ hs => hs.1
  have hr : ContinuousOn rocket (Set.uIcc 0 t) := by
    intro s hs
    exact (rocket_deriv s (hu s hs)).continuousAt.continuousWithinAt
  have hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun x => -rocket x / accel)
      (rocket s ^ 2) s := by
    intro s hs
    convert (rocket_deriv s (hu s hs)).neg.div_const accel using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hr.pow 2).intervalIntegrable]
  have hp : 0 < rocket t := by unfold rocket; positivity
  have hh : -rocket 0 / accel = -(400/6561) := by norm_num [rocket, accel]
  have hn : -rocket t / accel ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
  linarith

theorem infall_echo_budget (p : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) (h0 : p 0 = 1/10)
    (hc : Continuous p) (hz : ∀ s ∈ Set.uIcc 0 t, 0 ≤ p s ∧ p s ≤ 1/10)
    (hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt p (fallSlope (p s)) s) :
    (∫ s in (0 : ℝ)..t, gain 1 (p s)) ≤ 10840/41553 := by
  have hh := fall_integral p t h0 hc (fun s hs => ⟨(hz s hs).1, by linarith [(hz s hs).2]⟩) hd
  have hi : ContinuousOn (fun s => gain 1 (p s)) (Set.uIcc 0 t) := by
    have hj : Continuous (fun s => 2*1 - p s) := by fun_prop
    exact hc.continuousOn.div hj.continuousOn fun s hs => ne_of_gt (by linarith [(hz s hs).2])
  have hb : ∀ s ∈ Set.Icc 0 t, gain 1 (p s) ≤ 10/19 * p s := by
    intro s hs
    obtain ⟨hl,hr⟩ := hz s (by rwa [Set.uIcc_of_le ht])
    unfold gain
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hu : (∫ s in (0 : ℝ)..t, gain 1 (p s)) ≤ ∫ s in (0 : ℝ)..t, (10/19 : ℝ) * p s :=
    intervalIntegral.integral_mono_on ht hi.intervalIntegrable
      ((hc.intervalIntegrable 0 t).const_mul (10/19)) hb
  rw [intervalIntegral.integral_const_mul] at hu
  linarith

theorem echo_bias {A B r : ℝ} (hu : 0 ≤ A) (hb : A ≤ B)
    (hr : |r| ≤ 4/45 * 1 * A^6) :
    |(1+r)/2 - 1/2| ≤ 2/45 * B^6 := by
  have h6 := pow_le_pow_left₀ hu hb 6
  rw [abs_le] at hr ⊢
  constructor <;> linarith

/-- For geodesic data on a neighbourhood, even one nonzero derivative
of the measured flux fixes the unknown energy, hence the radial curvature. -/
theorem curvature_unique (u E G : ℝ) (p a b S : ℝ → ℝ) (c slopeS : ℝ)
    (hp : 0 < p u) (he : p u < E) (hg : p u < G)
    (h1 : HasDerivAt p (p u * a u) u)
    (h2 : HasDerivAt a (b u) u) (h3 : HasDerivAt b c u)
    (hs : HasDerivAt S slopeS u) (hn : slopeS ≠ 0)
    (hE : S =ᶠ[nhds u] (fun s => flux (gain E (p s)) (a s) (b s)))
    (hG : S =ᶠ[nhds u] (fun s => flux (gain G (p s)) (a s) (b s))) :
    E = G ∧ curvature E (p u) (b u) = curvature G (p u) (b u) := by
  have hD : ∀ H : ℝ, p u < H →
      S =ᶠ[nhds u] (fun s => flux (gain H (p s)) (a s) (b s)) →
      slopeS = (1 + gain H (p u)) * drift (a u) (b u) c (S u) := by
    intro H hh hS
    have h := schwarzian_deriv (fun s => gain H (p s)) a b u c
      (gain_deriv H u p (a u) (by linarith) h1) h2 h3
    rw [hS.eq_of_nhds]
    exact hs.unique (h.congr_of_eventuallyEq hS)
  have heq := unique_energy _ E G _ _ hp (by linarith) (by linarith)
    hn (hD E he hE) (hD G hg hG)
  exact ⟨heq, by rw [heq]⟩

theorem same_history_pair (w : ℝ) (hw : 0 < w) (hb : w ≤ 1/64) :
    flux (gain 1 (clock w)) (rate w) (slope w) =
      flux (gain 2 (clock w)) (rate w) (slope w) ∧
    curvature 2 (clock w) (slope w) < curvature 1 (clock w) (slope w) ∧
    gain 2 (clock w) < gain 1 (clock w) := by
  obtain ⟨hp,hl,_⟩ := two_gains w hw hb
  obtain ⟨hf,hg⟩ := identical_flux w hw hb
  obtain ⟨hR1,hR2,hr⟩ := geometry_differs _ hp hl
  exact ⟨hf.trans hg.symm, by unfold slope; rwa [hR1,hR2], echo_breaks_tie _ hp hl⟩

end
end ClockEcho
#print axioms ClockEcho.gain_from_metric
#print axioms ClockEcho.radial_rate
#print axioms ClockEcho.metric_gradient
#print axioms ClockEcho.metric_curvature
#print axioms ClockEcho.gain_deriv
#print axioms ClockEcho.echo_schwarzian
#print axioms ClockEcho.schwarzian_deriv
#print axioms ClockEcho.unique_energy
#print axioms ClockEcho.shared_flux
#print axioms ClockEcho.at_most_two
#print axioms ClockEcho.clock_deriv
#print axioms ClockEcho.rate_deriv
#print axioms ClockEcho.ray_deriv
#print axioms ClockEcho.two_gains
#print axioms ClockEcho.identical_flux
#print axioms ClockEcho.geometry_differs
#print axioms ClockEcho.kernel
#print axioms ClockEcho.echo_breaks_tie
#print axioms ClockEcho.schwarzschild_flux
#print axioms ClockEcho.schwarzschild_drift
#print axioms ClockEcho.fall_identifiable
#print axioms ClockEcho.rocket_deriv
#print axioms ClockEcho.rocket_echo_budget
#print axioms ClockEcho.infall_echo_budget
#print axioms ClockEcho.echo_bias
#print axioms ClockEcho.curvature_unique
#print axioms ClockEcho.same_history_pair
