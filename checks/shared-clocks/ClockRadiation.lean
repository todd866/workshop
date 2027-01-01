import ClockPressure
import ClockOverlap

/-! Radiation-tail stress. The spectral reduction to a signed delay measure
is analytical. Here the two measures represent its positive and negative parts. -/
namespace ClockRadiation
open MeasureTheory Set Filter Topology ClockPressure Real
noncomputable section

variable {M t b : ℝ} (μ ν : Measure (Span M)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def shifted (b t : ℝ) (s : Span M) := (t+b)/(t-s.val) - log (1-s.val/t)

theorem shifted_lim (s : Span M) (b : ℝ) :
    Tendsto (fun t => shifted b t s) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => 1 + (b+s.val)/(t-s.val)) atTop (𝓝 (1+0)) := by
    apply tendsto_const_nhds.add
    apply tendsto_const_nhds.div_atTop
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-s.val)
      (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have e : Tendsto (fun t : ℝ => 1 - s.val/t) atTop (𝓝 (1-0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  have hl := h.sub (e.log (by norm_num))
  simp only [add_zero, sub_zero, Real.log_one] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop s.val] with u hu
  unfold shifted
  have : u - s.val ≠ 0 := sub_ne_zero.mpr hu.ne'
  field_simp
  ring

theorem shifted_bound (s : Span M) (ht : 0 < t) (hM : 2*M ≤ t) (hb : |b| ≤ t) :
    ‖shifted b t s‖ ≤ 5 := by
  have h1 := s.property.1
  have h2 := s.property.2
  have hx : 0 < t - s.val := by linarith
  have h3 : 1/2 ≤ 1-s.val/t := by
    have := (div_le_iff₀ ht).mpr (by linarith : s.val ≤ 1/2*t)
    linarith
  have h4 : 1-s.val/t ≤ 1 := sub_le_self _ (div_nonneg h1 ht.le)
  have h5 := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) h3
  have h6 := Real.log_le_log (by linarith : 0 < 1-s.val/t) h4
  have h7 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  rw [one_div, Real.log_inv] at h5
  rw [Real.log_one] at h6
  obtain ⟨lo,hi⟩ := abs_le.mp hb
  have hd := (div_le_iff₀ hx).mpr (by linarith : t+b ≤ 4*(t-s.val))
  have he : 0 ≤ (t+b)/(t-s.val) := div_nonneg (by linarith) hx.le
  rw [Real.norm_eq_abs, abs_le]
  unfold shifted
  constructor <;> linarith

theorem shifted_integral (b : ℝ) :
    Tendsto (fun t => ∫ s, shifted b t s ∂μ) atTop (𝓝 (μ.real univ)) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (F := fun t => shifted b t) (f := fun _ => (1:ℝ)) (fun _ => (5:ℝ))
    (by
      filter_upwards [eventually_gt_atTop M, eventually_gt_atTop (0:ℝ)] with u hu hp
      have hc : Continuous (shifted b u : Span M → ℝ) := by
        unfold shifted
        exact (continuous_const.div (continuous_const.sub continuous_subtype_val)
          (fun s => (sub_pos.mpr (s.property.2.trans_lt hu)).ne')).sub
          ((continuous_const.sub (continuous_subtype_val.div_const u)).log (fun s =>
            (sub_pos.mpr ((div_lt_one hp).mpr (s.property.2.trans_lt hu))).ne'))
      exact hc.aestronglyMeasurable)
    (by
      filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (2*M),
        eventually_ge_atTop |b|] with u hu hm hb
      exact Eventually.of_forall (fun s => shifted_bound s hu hm hb))
    (integrable_const _) (Eventually.of_forall (fun s => shifted_lim s b))
  simpa [integral_const] using h

/-- The phase measure has total signed mass -A²/4. The expression below
is (t+b)²(e(t)-E), with an arbitrary integration constant C. -/
def residual (b C t : ℝ) :=
  C + ((∫ s, shifted b t s ∂μ) - (∫ s, shifted b t s ∂ν)
    - (μ.real univ - ν.real univ)*log t)/(4*π^2)

theorem log_coefficient {A : ℝ} (b C : ℝ)
    (mass : μ.real univ - ν.real univ = -A^2/4) :
    Tendsto (fun t => residual μ ν b C t - A^2/(16*π^2)*log t)
      atTop (𝓝 (C - A^2/(16*π^2))) := by
  have h := ((shifted_integral μ b).sub (shifted_integral ν b)).div_const (4*π^2)
  rw [mass] at h
  have e := h.const_add C
  rw [show C + -A^2/4/(4*π^2) = C - A^2/(16*π^2) by ring] at e
  apply e.congr'
  filter_upwards with t
  unfold residual
  rw [mass]
  ring

theorem residual_unbounded {A : ℝ} (b C : ℝ) (hA : 0 < A)
    (mass : μ.real univ - ν.real univ = -A^2/4) :
    Tendsto (residual μ ν b C) atTop atTop := by
  have h := (log_coefficient μ ν b C mass).add_atTop
    (Real.tendsto_log_atTop.const_mul_atTop (by positivity : 0 < A^2/(16*π^2)))
  simpa only [sub_add_cancel] using h

/-- A bounded correction after multiplying by (t+b)² cannot cancel
the residual. This includes an a⁻⁸ density in the unscaled equations. -/
theorem no_exact_balance {A b C L : ℝ} (hA : 0 < A)
    (mass : μ.real univ - ν.real univ = -A^2/4)
    {other : ℝ → ℝ} (floor : ∀ᶠ t in atTop, L ≤ other t)
    (balance : ∀ᶠ t in atTop, residual μ ν b C t + other t = 0) : False := by
  obtain ⟨t, hi, hf, he⟩ := (((residual_unbounded μ ν b C hA mass).eventually
    (eventually_gt_atTop (-L))).and (floor.and balance)).exists
  linarith

/-- Differentiating the rescaled energy difference cancels W and W'. -/
theorem energy_deriv {W V : ℝ → ℝ} {d : ℝ} (E b : ℝ)
    (hW : HasDerivAt W (V t) t) (hV : HasDerivAt V d t) :
    HasDerivAt (fun x => E*(x+b)^2 + (W x - (x+b)*V x)/2)
      ((t+b)*(2*E-d/2)) t := by
  have hx := (hasDerivAt_id' t).add_const b
  convert (((hx.fun_pow 2).const_mul E).add
    ((hW.sub (hx.mul hV)).div_const 2)) using 1
  ring

/-- W is the variance difference between two histories with equal affine
tails, V its first derivative, E the constant difference of particle energies.
The equality of their observed energies need only hold in a neighbourhood. -/
theorem energy_window {W V : ℝ → ℝ} {E : ℝ} (ht : M < t) (hu : 0 < t+b)
    (hW : ∀ᶠ x in 𝓝 t, HasDerivAt W (V x) x)
    (hV : ∀ᶠ x in 𝓝 t, HasDerivAt V
      ((moment μ 2 x - moment ν 2 x)/(2*π^2)) x)
    (data : (fun x => E*(x+b)^2 + (W x - (x+b)*V x)/2) =ᶠ[𝓝 t] fun _ => 0) :
    μ = ν ∧ E = 0 := by
  have two : moment μ 2 =ᶠ[𝓝 t] fun x => moment ν 2 x + 8*π^2*E := by
    filter_upwards [hW, hV, data.eventuallyEq_nhds, Ioi_mem_nhds (show -b < t by linarith)]
      with x hw hv hd hp
    have e := (energy_deriv E b hw hv).unique
      ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hd)
    have pos : 0 < x+b := by change -b < x at hp; linarith
    have z := (mul_eq_zero.mp e).resolve_left pos.ne'
    field_simp at z
    linarith
  have three := lift_window μ ν ht 1 two
  have four := lift_window μ ν ht 2 (b := 0) (by simpa using three)
  have h := (window_unique μ ν ht (b := 0) (by simpa using four)).1
  have e : moment μ 2 t = moment ν 2 t + 8*π^2*E := two.eq_of_nhds
  rw [h] at e
  exact ⟨h, (mul_eq_zero.mp (show 8*π^2*E = 0 by linarith)).resolve_left (by positivity)⟩

/-- Ideal photon radiation would have p = ρ/3 identically. This equation
is the conservation law for the state difference, in conformal units. -/
theorem conservation {u W V d E : ℝ} (hu : 0 < u) :
    (-(d/(2*u)) + V/u^2 - W/u^3) =
      ((E - V/(2*u) + W/(2*u^2)) -
        3*(E/3 + d/6 - V/(2*u) + W/(2*u^2)))/u := by
  field_simp
  ring

/-- On a linear background u = t+b, conservation of scaled stress plus the
first-order Hamiltonian constraint imply the linearised Einstein trace.
κ = 8πG/3. R is the undetermined amount of extra ordinary radiation. -/
theorem linearised_trace {A κ R p fpp : ℝ} {e fp : ℝ → ℝ}
    (hA : 0 < A) (hu : 0 < t+b)
    (conserved : HasDerivAt e ((e t - 3*p)/(t+b)) t)
    (velocity : HasDerivAt fp fpp t)
    (first : (fun x => 2*A*fp x) =ᶠ[𝓝 t] fun x => κ*(e x+R)) :
    6*fpp/(A*(t+b))^3 = 3*κ*(e t - 3*p)/(A*(t+b))^4 := by
  have h := (velocity.const_mul (2*A)).unique
    (((conserved.add_const R).const_mul κ).congr_of_eventuallyEq first)
  field_simp at h ⊢
  linarith only [h]

/-- Give the scalar field and an unknown constant radiation correction to
the linearised constraint. Observable slopes which differ only by a constant
on a late interval force the signed difference of delay measures to vanish.
The astronomical inverse problem after this implication is analytical. -/
theorem geometry_window {A κ E R K : ℝ} {W V fp : ℝ → ℝ}
    (hκ : 0 < κ) (ht : M < t) (hu : 0 < t+b)
    (hW : ∀ᶠ x in 𝓝 t, HasDerivAt W (V x) x)
    (hV : ∀ᶠ x in 𝓝 t, HasDerivAt V
      ((moment μ 2 x - moment ν 2 x)/(2*π^2)) x)
    (first : ∀ᶠ x in 𝓝 t, 2*A*fp x = κ*(R+E+(W x - (x+b)*V x)/(2*(x+b)^2)))
    (data : fp =ᶠ[𝓝 t] fun _ => K) :
    μ = ν ∧ R+E = 2*A*K/κ := by
  have e := energy_window μ ν (E := R+E-2*A*K/κ) ht hu hW hV (by
    filter_upwards [first, data, Ioi_mem_nhds (show -b < t by linarith)] with x hf hx hp
    have pos : 0 < x+b := by change -b < x at hp; linarith
    change fp x = K at hx
    rw [hx] at hf
    field_simp at hf ⊢
    linarith only [hf])
  exact ⟨e.1, sub_eq_zero.mp e.2⟩

/-- The forced component of the slope has a nonzero log coefficient,
which survives a correction tending to zero on the same scale. -/
theorem slope_residual {A κ C H : ℝ} {other fp : ℝ → ℝ} (hA : 0 < A)
    (mass : μ.real univ - ν.real univ = -A^2/4)
    (bg : Tendsto other atTop (𝓝 0))
    (first : ∀ᶠ t in atTop, 2*A*((t+b)^2*(fp t-H)) =
      κ*(residual μ ν b C t + other t)) :
    Tendsto (fun t => (t+b)^2*(fp t-H) - κ*A/(32*π^2)*log t)
      atTop (𝓝 (κ/(2*A)*(C - A^2/(16*π^2)))) := by
  have h := ((log_coefficient μ ν b C mass).add bg).const_mul (κ/(2*A))
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [first] with t he
  field_simp
  linarith only [congrArg (fun x : ℝ => π^2*x) he]

/-- A constant offset in the first-order log pair correlation is invisible
to the local covariance inverse, which differentiates in distance. -/
theorem constant_log_pair {w : ℝ → ℝ} (hw : Continuous w) {D V k offset r : ℝ}
    (hk : 0 < k) (hr : 0 < r)
    (data : ∀ᶠ L in 𝓝 (2*r), -2*k*(V - ClockOverlap.cov w D L) = offset) :
    w r = 0 := by
  have e : (fun _ => V + offset/(2*k)) =ᶠ[𝓝 (2*r)] ClockOverlap.cov w D := by
    filter_upwards [data] with L he
    field_simp
    linarith
  have h := ClockOverlap.local_inverse hw D (2*r) (by positivity) e
  simpa [ClockOverlap.recover] using h.symm

/-- A window of pair statistics on one late slice. The two histories have
common A,b at order zero, and constant but unknown first-order differences
in the emissivity and extra radiation. f is the difference of metric responses.
w is the resulting difference of the first-order conformal intensities. -/
theorem pair_geometry_window
    {A κ Γ dΓ E R k offset depth obs count : ℝ} {W V f fp w : ℝ → ℝ}
    (hA : 0 < A) (hκ : 0 < κ) (hΓ : 0 < Γ) (hk : 0 < k)
    (ht : M < t) (hu : 0 < t+b) (late : t < obs)
    (hW : ∀ᶠ x in 𝓝 t, HasDerivAt W (V x) x)
    (hV : ∀ᶠ x in 𝓝 t, HasDerivAt V
      ((moment μ 2 x - moment ν 2 x)/(2*π^2)) x)
    (first : ∀ᶠ x in 𝓝 t, 2*A*fp x = κ*(R+E+(W x - (x+b)*V x)/(2*(x+b)^2)))
    (hf : ∀ᶠ x in 𝓝 t, HasDerivAt f (fp x) x)
    (hw : Continuous w)
    (rate : ∀ᶠ x in 𝓝 t, w (obs-x) = dΓ*(A*(x+b))^4 + 4*Γ*(A*(x+b))^3*f x)
    (data : (fun L => -2*k*(count - ClockOverlap.cov w depth L)) =ᶠ[𝓝 (2*(obs-t))]
      fun _ => offset) : μ = ν := by
  have cont : Continuous (fun x : ℝ => 2*(obs-x)) := by fun_prop
  have z : f =ᶠ[𝓝 t] fun x => (-dΓ*A/(4*Γ))*(x+b) := by
    have ev := (cont.tendsto t).eventually data.eventuallyEq_nhds
    filter_upwards [ev, rate, Iio_mem_nhds late,
      Ioi_mem_nhds (show -b < t by linarith)] with x hx h hx1 hx2
    have pos : 0 < x+b := by change -b < x at hx2; linarith
    have hz := constant_log_pair hw hk (sub_pos.mpr hx1) hx
    have zero : (A*(x+b))^3 * (dΓ*A*(x+b)+4*Γ*f x) = 0 := by
      rw [h] at hz
      linarith
    have v := (mul_eq_zero.mp zero).resolve_left (by positivity)
    field_simp
    linarith
  apply (geometry_window μ ν (K := -dΓ*A/(4*Γ)) hκ ht hu hW hV first ?_).1
  filter_upwards [hf,z.eventuallyEq_nhds] with x hd he
  have hh := hd.unique (((((hasDerivAt_id' x).add_const b).const_mul
    (-dΓ*A/(4*Γ)))).congr_of_eventuallyEq he)
  simpa using hh

/-- Three interlacing zeros via Rolle's theorem. -/
theorem interlace {f : ℝ → ℝ} {a b c d : ℝ} (hc : Continuous f)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (e : f a = f b) (g : f b = f c) (h : f c = f d) :
    ∃ x y z, a < x ∧ x < y ∧ y < z ∧ z < d ∧
      deriv f x = 0 ∧ deriv f y = 0 ∧ deriv f z = 0 := by
  obtain ⟨x, hx, ex⟩ := exists_deriv_eq_zero ab hc.continuousOn e
  obtain ⟨y, hy, ey⟩ := exists_deriv_eq_zero bc hc.continuousOn g
  obtain ⟨z, hz, ez⟩ := exists_deriv_eq_zero cd hc.continuousOn h
  exact ⟨x,y,z,hx.1,hx.2.trans hy.1,hy.2.trans hz.1,hz.2,ex,ey,ez⟩

/-- Four equal readings force the conformal intensity difference to vanish
at three distinct lookback distances. The two vanishing derivatives at
the outer contact are essential. -/
theorem three_zeros {w : ℝ → ℝ} (hw : Continuous w) {D a b c d : ℝ}
    (ha : 0 < a) (ab : a < b) (bc : b < c) (cd : c < d) (hd : d < 2*D)
    (e : ClockOverlap.cov w D a = ClockOverlap.cov w D b)
    (g : ClockOverlap.cov w D b = ClockOverlap.cov w D c)
    (h : ClockOverlap.cov w D c = ClockOverlap.cov w D d) :
    ∃ x y z, a < x ∧ x < y ∧ y < z ∧ z < 2*D ∧
      w (x/2) = 0 ∧ w (y/2) = 0 ∧ w (z/2) = 0 := by
  have cm (j : ℕ) : Continuous (ClockOverlap.moment w D j) :=
    continuous_iff_continuousAt.mpr (fun L => (ClockOverlap.moment_rate hw D j L).continuousAt)
  have cm0 := cm 0
  have cm2 := cm 2
  have cm3 := cm 3
  have K : Continuous (ClockOverlap.cov w D) := by rw [ClockOverlap.decompose hw]; fun_prop
  have K1 : Continuous (deriv (ClockOverlap.cov w D)) := by rw [ClockOverlap.cov_first hw]; fun_prop
  have end0 (j : ℕ) : ClockOverlap.moment w D j (2*D) = 0 := by
    simp [ClockOverlap.moment]
  have end1 : deriv (ClockOverlap.cov w D) (2*D) = 0 := by
    simp [ClockOverlap.cov_first hw, end0]
  obtain ⟨l,m,n,al,lm,mn,nd,el,em,en⟩ := interlace K ab bc cd e g h
  obtain ⟨r,s,t,lr,rs,st,tf,er,es,et⟩ :=
    interlace K1 lm mn (nd.trans hd) (el.trans em.symm) (em.trans en.symm) (en.trans end1.symm)
  have zero {p : ℝ} (hp : 0 < p) (ep : deriv (deriv (ClockOverlap.cov w D)) p = 0) :
      ClockOverlap.moment w D 0 p = 0 := by
    rw [ClockOverlap.cov_second hw] at ep
    exact (mul_eq_zero.mp ep).resolve_left (by positivity)
  have pr := (ha.trans al).trans lr
  have ps := pr.trans rs
  have zr := zero pr er
  have zs := zero ps es
  have zt := zero (ps.trans st) et
  obtain ⟨x,y,z,rx,xy,yz,zf,zx,zy,zz⟩ :=
    interlace cm0 rs st tf (zr.trans zs.symm) (zs.trans zt.symm) (zt.trans (end0 0).symm)
  have van {p : ℝ} (ep : deriv (ClockOverlap.moment w D 0) p = 0) : w (p/2) = 0 := by
    rw [(ClockOverlap.moment_rate hw D 0 p).deriv, pow_zero, one_mul] at ep
    linarith
  exact ⟨x,y,z,(al.trans lr).trans rx,xy,yz,zf,van zx,van zy,van zz⟩

/-- ψ is the conformal intensity difference divided by a nonzero cubic
scale factor. An affine nuisance does not contribute to its curvature. -/
theorem four_distances {w ψ : ℝ → ℝ} (hw : Continuous w) {D a b c d : ℝ}
    (ha : 0 < a) (ab : a < b) (bc : b < c) (cd : c < d) (hd : d < 2*D)
    (smooth : Continuous ψ) (slope : Continuous (deriv ψ))
    (link : ∀ x ∈ Set.Ioo a (2*D), w (x/2) = 0 → ψ x = 0)
    (bend : ∀ x ∈ Set.Ioo a (2*D), deriv (deriv ψ) x ≠ 0)
    (e : ClockOverlap.cov w D a = ClockOverlap.cov w D b)
    (g : ClockOverlap.cov w D b = ClockOverlap.cov w D c)
    (h : ClockOverlap.cov w D c = ClockOverlap.cov w D d) : False := by
  obtain ⟨x,y,z,ax,xy,yz,zd,zx,zy,zz⟩ := three_zeros hw ha ab bc cd hd e g h
  have v := link x ⟨ax,xy.trans (yz.trans zd)⟩ zx
  have u := link y ⟨ax.trans xy,yz.trans zd⟩ zy
  have q := link z ⟨(ax.trans xy).trans yz,zd⟩ zz
  obtain ⟨r,hr,er⟩ := exists_deriv_eq_zero xy smooth.continuousOn (v.trans u.symm)
  obtain ⟨s,hs,es⟩ := exists_deriv_eq_zero yz smooth.continuousOn (u.trans q.symm)
  obtain ⟨i,hi,ei⟩ := exists_deriv_eq_zero (hr.2.trans hs.1) slope.continuousOn (er.trans es.symm)
  exact bend i ⟨(ax.trans hr.1).trans hi.1,hi.2.trans (hs.2.trans zd)⟩ ei

end
end ClockRadiation

#print axioms ClockRadiation.shifted_lim
#print axioms ClockRadiation.shifted_bound
#print axioms ClockRadiation.shifted_integral
#print axioms ClockRadiation.log_coefficient
#print axioms ClockRadiation.residual_unbounded
#print axioms ClockRadiation.no_exact_balance
#print axioms ClockRadiation.energy_deriv
#print axioms ClockRadiation.energy_window
#print axioms ClockRadiation.conservation
#print axioms ClockRadiation.linearised_trace
#print axioms ClockRadiation.geometry_window
#print axioms ClockRadiation.slope_residual
#print axioms ClockRadiation.constant_log_pair
#print axioms ClockRadiation.pair_geometry_window
#print axioms ClockRadiation.interlace
#print axioms ClockRadiation.three_zeros
#print axioms ClockRadiation.four_distances
