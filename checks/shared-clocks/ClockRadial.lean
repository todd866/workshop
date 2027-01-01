import Mathlib

/-! Spherical waves. The positive integral comparison for the leading
strip is analytical. Here we verify the resulting estimates, the return
signal from that strip, and its effect throughout the interior. -/
namespace ClockRadial
noncomputable section
open Set Real Filter Topology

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


/-- I is the weighted strip integral, Δ the lost comparison length.
The linear comparison costs at most 9K, with K = p/(64 log p). -/
theorem absorb {I Δ K : ℝ} (hK : 0 ≤ K)
    (hd : Δ ≤ 4*I) (hi : I ≤ 9*K + Δ/32) : I ≤ 11*K := by linarith

theorem layer_bound {p l I H : ℝ} (hp : 0 < p) (hl : 0 < l)
    (hi : I ≤ 11*(p/(64*l))) (hh : H ≤ p^2/(256*l)) :
    H + p*I/4 ≤ 3*p^2/(64*l) := by
  have h := mul_le_mul_of_nonneg_left hi hp.le
  field_simp at hh h ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left h hp.le]

theorem low_force {w d p : ℝ} (hp : 0 < p) (hd : p ≤ d)
    (hw : 0 ≤ w) (hu : w ≤ p/64) :
    w/8 ≤ w*(max 0 (1-2*w/d))^2/4 := by
  have hd' : 0 < d := hp.trans_le hd
  have h : 2*w/d ≤ 1/32 := (div_le_iff₀ hd').mpr (by linarith)
  have k : 31/32 ≤ max 0 (1-2*w/d) := le_max_of_le_right (by linarith)
  have z : (1:ℝ)/2 ≤ (max 0 (1-2*w/d))^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left z hw]

/-- W is r*u along the shell, V its outgoing derivative, and D its
transverse derivative. A small upper bound on D forces a large V. -/
theorem strip {W V D : ℝ → ℝ} {p l Y : ℝ}
    (hp : 0 < p) (hl : 0 < l) (hy : Y ∈ Icc (0:ℝ) 1)
    (w0 : W 0 = 0) (v0 : V 0 = 0) (hit : W Y = p/64)
    (dw : ∀ y ∈ Icc 0 Y, HasDerivAt W (D y) y)
    (dv : ∀ y ∈ Icc (0:ℝ) 1, HasDerivAt V
      (W y*(max 0 (1-2*W y/(p+1-y)))^2/4) y)
    (pos : ∀ y ∈ Icc (0:ℝ) 1, 0 ≤ W y)
    (small : ∀ y ∈ Icc 0 Y, W y ≤ p/64)
    (slope : ∀ y ∈ Icc 0 Y, D y ≤ 3*p^2/(64*l)) :
    l/3072 ≤ V 1 := by
  let M := 3*p^2/(64*l)
  have m : 0 < M := by unfold M; positivity
  have h := rise (w := fun y => 16*M*V y - W y ^ 2) hy.1 (by
    intro y h
    have h1 : y ∈ Icc (0:ℝ) 1 := ⟨h.1,h.2.trans hy.2⟩
    have g := low_force (d := p+1-y) hp (by linarith [h1.2]) (pos y h1) (small y h)
    have d : D y ≤ M := slope y h
    refine ⟨_, ((dv y h1).const_mul (16*M)).sub ((dw y h).pow 2), ?_⟩
    norm_num
    linarith only [mul_le_mul_of_nonneg_left g m.le,
      mul_le_mul_of_nonneg_left d (pos y h1)])
  rw [v0,w0,hit] at h
  have up : V Y ≤ V 1 := rise hy.2 (by
    intro y h
    have k := pos y ⟨hy.1.trans h.1,h.2⟩
    exact ⟨_,dv _ ⟨hy.1.trans h.1,h.2⟩,by positivity⟩)
  apply le_trans _ up
  unfold M at h
  field_simp at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith

/-- Exact reduced radial equation on 0 ≤ q ≤ p. D is the partial
derivative of W with respect to p. Only the axis identity is needed
at r=0. The shell supplies the single trace D(p,0). -/
structure Interior where
  W : ℝ → ℝ → ℝ
  U : ℝ → ℝ → ℝ
  D : ℝ → ℝ → ℝ
  rel : ∀ p q, 0 ≤ q → q ≤ p → W p q = (p-q)/2*U p q
  axis : ∀ p, 0 ≤ p → U p p = 2*D p p
  pos : ∀ p q, 0 ≤ q → q ≤ p → 0 ≤ W p q
  dp : ∀ p q, 0 ≤ q → q ≤ p → HasDerivAt (fun s => W s q) (D p q) p
  dq : ∀ p q, 0 ≤ q → q ≤ p →
    HasDerivAt (D p) (W p q*(max 0 (1-U p q))^2/4) q

namespace Interior
variable (e : Interior)

def incoming (p : ℝ) := e.D p 0

theorem strengthen {p q : ℝ} (hq : 0 ≤ q) (hp : q ≤ p) : e.incoming p ≤ e.D p q := by
  apply rise (w := e.D p) hq
  intro x hx
  have k := e.pos p x hx.1 (hx.2.trans hp)
  exact ⟨_,e.dq _ _ hx.1 (hx.2.trans hp),by positivity⟩

theorem lower {p q L : ℝ} (hq : 0 ≤ q) (hp : q ≤ p) (hL : 0 ≤ L)
    (h : ∀ s ∈ Icc ((p+q)/2) p, L ≤ e.incoming s) :
    L ≤ e.U p q := by
  have m : q ≤ (p+q)/2 := by linarith
  have n : (p+q)/2 ≤ p := by linarith
  rcases hp.eq_or_lt with eq|lt
  · subst q
    rw [e.axis _ hq]
    have a := (h p ⟨n,le_rfl⟩).trans (e.strengthen hq le_rfl)
    linarith
  have k := rise (w := fun s => e.W s q - s*L) n (by
    intro s hs
    have qs := m.trans hs.1
    refine ⟨_,(e.dp s q hq qs).sub ((hasDerivAt_id' s).mul_const L), ?_⟩
    linarith [(h _ hs).trans (e.strengthen hq qs)])
  rw [e.rel p q hq hp] at k
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith [e.pos _ q hq m]

/-- A transition certificate on the strip [-1,0] in q, shifted by
one. The bounds on I and Δ come from the linear kernel comparison.
The sup bound on the initial derivative uses only large p. -/
structure Layer (p : ℝ) where
  W : ℝ → ℝ
  D : ℝ → ℝ
  V : ℝ → ℝ
  I : ℝ
  Δ : ℝ
  H : ℝ
  Y : ℝ
  hy : Y ∈ Icc (0:ℝ) 1
  w0 : W 0 = 0
  v0 : V 0 = 0
  hit : W Y = p/64
  dw : ∀ y ∈ Icc 0 Y, HasDerivAt W (D y) y
  dv : ∀ y ∈ Icc (0:ℝ) 1, HasDerivAt V
      (W y*(max 0 (1-2*W y/(p+1-y)))^2/4) y
  pos : ∀ y ∈ Icc (0:ℝ) 1, 0 ≤ W y
  small : ∀ y ∈ Icc 0 Y, W y ≤ p/64
  lost : Δ ≤ 4*I
  linear : I ≤ 9*(p/(64*log p)) + Δ/32
  initial : H ≤ p^2/(256*log p)
  transverse : ∀ y ∈ Icc 0 Y, D y ≤ H + p*I/4

theorem returns {p : ℝ} (hp : 1 < p) (s : Layer p)
    (matchV : s.V 1 = e.incoming p) : log p/3072 ≤ e.incoming p := by
  have pos : 0 < p := by linarith
  have k := log_pos hp
  have hi := absorb (by positivity) s.lost s.linear
  rw [← matchV]
  exact strip pos k s.hy s.w0 s.v0 s.hit s.dw s.dv s.pos s.small
    fun y h => (s.transverse y h).trans (layer_bound pos k hi s.initial)

def covered : Prop := ∃ P : ℝ, ∀ p ≥ P, ∃ a : Layer p, a.V 1 = e.incoming p

theorem grows (h : e.covered) : Tendsto e.incoming atTop atTop := by
  obtain ⟨P,hP⟩ := h
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventually_ge_atTop P, eventually_gt_atTop (1:ℝ),
    eventually_ge_atTop (exp (3072*a))] with p hp h1 he
  obtain ⟨s,hs⟩ := hP p hp
  have hl : 3072*a ≤ log p := by
    rw [← exp_le_exp,exp_log (by linarith : 0 < p)]
    exact he
  linarith [e.returns h1 s hs]

theorem recruit (h : e.covered) (a : ℝ) :
    ∃ P : ℝ, ∀ p ≥ P, ∀ q ∈ Icc (0:ℝ) p, a ≤ e.U p q := by
  obtain ⟨S,hS⟩ := eventually_atTop.1 ((tendsto_atTop.mp (e.grows h)) (max 0 a))
  refine ⟨2*S,fun p hp q hq => (le_max_right _ _).trans
    (e.lower hq.1 hq.2 (le_max_left _ _) ?_)⟩
  intro s hs
  exact hS s (by linarith [hs.1,hq.1])

theorem free {p q : ℝ} (hq : 0 ≤ q) (hp : q ≤ p)
    (sat : ∀ s ∈ Icc (0:ℝ) p, 1 ≤ e.U p s) :
    e.D p q = e.incoming p := by
  have up := e.strengthen hq hp
  have down := rise (w := fun s => -e.D p s) hq (by
    intro s hs
    have k := hs.2.trans hp
    refine ⟨_,(e.dq _ _ hs.1 k).neg, ?_⟩
    rw [max_eq_left (sub_nonpos.mpr (sat _ ⟨hs.1,k⟩))]
    simp)
  exact le_antisymm (neg_le_neg_iff.mp down) up

/-- Late interior phase is twice a value of the incoming derivative
at some intermediate argument. This includes the centre. -/
theorem sample (h : e.covered) :
    ∃ P : ℝ, ∀ p q, P ≤ q → q ≤ p →
      ∃ z ∈ Icc q p, e.U p q = 2*e.incoming z := by
  obtain ⟨S,hS⟩ := e.recruit h 1
  refine ⟨max 0 S,fun p q hq hp => ?_⟩
  have lo := (le_max_left _ _).trans hq
  have hi := (le_max_right _ _).trans hq
  rcases hp.eq_or_lt with eq|lt
  · subst p
    exact ⟨q,⟨le_rfl,le_rfl⟩,by rw [e.axis _ lo,e.free lo le_rfl (hS q hi)]⟩
  obtain ⟨z,hz,eq⟩ := exists_deriv_eq_slope (fun s => e.W s q) lt
    (fun x hx => (e.dp _ q lo hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (e.dp _ q lo hx.1.le).differentiableAt.differentiableWithinAt)
  rw [(e.dp z q lo hz.1.le).deriv,e.free lo hz.1.le (hS _ (hi.trans hz.1.le)),
    e.rel _ _ lo lt.le,e.rel _ _ lo le_rfl,eq_div_iff (sub_pos.mpr lt).ne'] at eq
  refine ⟨z,Ioo_subset_Icc_self hz,?_⟩
  apply mul_left_cancel₀ (sub_pos.mpr lt).ne'
  linarith

/-- A shrinking active layer makes the incoming derivative vary slowly.
Here the slope bound comes from differentiating the shell integral. -/
theorem patch (h : e.covered) (slow : Tendsto (deriv e.incoming) atTop (𝓝 0))
    (reg : ∀ᶠ t in atTop, DifferentiableAt ℝ e.incoming t)
    {R ε : ℝ} (hr : 0 ≤ R) (he : 0 < ε) :
    ∃ T : ℝ, ∀ t ≥ T, ∀ r ∈ Icc (0:ℝ) R, |e.U (t+r) (t-r) - e.U t t| < ε := by
  let δ := ε/(2*R+1)
  have hd : 0 < δ := by unfold δ; positivity
  have idn : δ*(2*R+1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨P,hP⟩ := e.sample h
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 reg
  obtain ⟨S,hS⟩ := Metric.tendsto_atTop.mp slow δ hd
  let B := max P (max Q S)
  have a : P ≤ B := le_max_left _ _
  have b : Q ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have c : S ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  have osc (x y : ℝ) (hx : B ≤ x) (hy : x ≤ y) (k : y-x ≤ R) :
      |e.incoming y-e.incoming x| ≤ δ*R := by
    rcases hy.eq_or_lt with eq|lt
    · rw [eq,sub_self,abs_zero]; positivity
    obtain ⟨z,hz,d⟩ := exists_deriv_eq_slope e.incoming lt
      (fun s hs => (hQ _ (b.trans (hx.trans hs.1))).continuousAt.continuousWithinAt)
      (fun s hs => (hQ _ (b.trans (hx.trans hs.1.le))).differentiableWithinAt)
    have m := hS z (c.trans (hx.trans hz.1.le))
    rw [Real.dist_eq,sub_zero,d,abs_div,abs_of_pos (sub_pos.mpr lt),
      div_lt_iff₀ (sub_pos.mpr lt)] at m
    exact m.le.trans (mul_le_mul_of_nonneg_left k hd.le)
  refine ⟨B+R,fun t ht r hR => ?_⟩
  obtain ⟨r0,r1⟩ := hR
  obtain ⟨z,hz,f⟩ := hP (t+r) (t-r) (by linarith) (by linarith)
  obtain ⟨j,hj,g⟩ := hP t t (by linarith) le_rfl
  have je := le_antisymm hj.2 hj.1
  subst j
  have sub : |e.incoming z - e.incoming t| ≤ δ*R := by
    rcases le_total t z with k|k
    · exact osc _ _ (by linarith) k (by linarith [hz.2])
    rw [abs_sub_comm]
    exact osc _ _ (by linarith [hz.1]) k (by linarith [hz.1])
  rw [f,g,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

end Interior

namespace Exterior

/-- Expanding flat slices of a spherical vacuum with mass parameter
m=GM and H²=8πG V(0)/3. The boundary is a *light* ray, not a claim
of nonlinear activation there. -/
def flow (H m r : ℝ) := √((H*r)^2+2*m/r)

theorem constraint (v dv r : ℝ) (h : r ≠ 0) :
    r^2*((-dv-2*v/r)^2-(dv^2+2*(v/r)^2)) =
      2*(v^2+2*r*v*dv) := by
  field_simp
  ring

theorem momentum (v dv r : ℝ) (hr : 0 < r) :
    -(dv*r-v)/r^2 = (-dv - (-v/r))/r := by
  field_simp
  ring

/-- A field and its opposite have identical canonical stress tensor
components. Here k is the contracted gradient square, z is the metric
component and V the common potential. -/
theorem same_stress (a b k z V : ℝ) :
    (-a)*(-b)-z*(k/2+V) = a*b-z*(k/2+V) := by ring

theorem shell_mass (H m r : ℝ) (hm : 0 ≤ m) (hr : 0 < r) :
    r * flow H m r ^ 2 = H^2*r^3+2*m := by
  unfold flow
  rw [sq_sqrt (by positivity)]
  field_simp

theorem extra (H m r : ℝ) (hm : 0 ≤ m) (hr : 0 < r) :
    0 ≤ flow H m r - H*r := by
  unfold flow
  rw [sub_nonneg]
  apply le_trans (le_abs_self _)
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

/-- The excess over the pure de Sitter drift decreases outwards. -/
theorem falls {H m a b : ℝ} (hh : 0 ≤ H) (hm : 0 ≤ m) (ha : 0 < a) (hab : a ≤ b) :
    flow H m b - H*b ≤ flow H m a - H*a := by
  have hb := ha.trans_le hab
  have aa := extra H m a hm ha
  have ab := extra H m b hm hb
  have ma : (flow H m a)^2 = (H*a)^2 + 2*m/a := sq_sqrt (by positivity)
  have mb : (flow H m b)^2 = (H*b)^2 + 2*m/b := sq_sqrt (by positivity)
  have z := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*m) ha hab
  by_contra! h
  have h1 := sq_lt_sq₀ aa ab |>.mpr h
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hab hh) h.le aa (mul_nonneg hh hb.le)
  linarith

/-- The two radial worldlines in the undisturbed exterior geometry.
Their continuation after a first meeting is used only for comparison. -/
structure Rays (H m R : ℝ) where
  light : ℝ → ℝ
  dust : ℝ → ℝ
  hr : 0 < R
  hm : 0 ≤ m
  hh : 0 ≤ H
  start : light 0 = R
  order : R < dust 0
  outside : ∀ t ≥ 0, R ≤ light t ∧ R ≤ dust t
  dl : ∀ t ≥ 0, HasDerivAt light (flow H m (light t)+1) t
  dd : ∀ t ≥ 0, HasDerivAt dust (flow H m (dust t)) t

variable {H m R : ℝ} (e : Rays H m R)

def sep (t : ℝ) := e.dust t - e.light t

def drift (t : ℝ) := flow H m (e.dust t) - (flow H m (e.light t)+1)

theorem gap {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (sep e) (drift e t) t :=
  (e.dd _ ht).sub (e.dl _ ht)

theorem lag {t : ℝ} (ht : 0 ≤ t) :
    H*sep e t - (1+(flow H m R-H*R)) ≤ drift e t := by
  obtain ⟨a,b⟩ := e.outside t ht
  have h := falls e.hh e.hm e.hr a
  have g := extra H m _ e.hm (e.hr.trans_le b)
  unfold sep drift
  linarith

theorem closing {t : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ sep e t) :
    drift e t ≤ H*sep e t - 1 := by
  have g := falls e.hh e.hm (e.hr.trans_le (e.outside t ht).1) (sub_nonneg.mp hd)
  unfold sep drift
  linarith

theorem barrier (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => exp (-H*s)*(sep e s-c))
      (exp (-H*t)*(drift e t - H*sep e t + H*c)) t := by
  convert (((hasDerivAt_id' t).const_mul (-H)).exp.mul
    ((gap e ht).sub_const c)) using 1
  ring

/-- Sufficient initial separation for permanent exclusion. -/
theorem unreachable (hh : 0 < H) (h : 1+(flow H m R-H*R) ≤ H*sep e 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 < sep e t := by
  let c := (1+(flow H m R-H*R))/H
  have hc : H*c = 1+(flow H m R-H*R) := by unfold c; field_simp
  have pc : 0 < c := by
    have g := extra H m R e.hm e.hr
    unfold c; exact div_pos (by linarith) hh
  have l : c ≤ sep e 0 := le_of_mul_le_mul_left (by linarith) hh
  have k := rise (w := fun s => exp (-H*s)*(sep e s-c)) ht (by
    intro s hs
    exact ⟨_,barrier e c hs.1,mul_nonneg (exp_pos _).le (by linarith [lag e hs.1])⟩)
  have j := nonneg_of_mul_nonneg_right
    ((mul_nonneg (exp_pos _).le (sub_nonneg.mpr l)).trans k) (exp_pos _)
  exact pc.trans_le (sub_nonneg.mp j)

/-- A normal observer initially less than one Hubble length ahead
is reached. This includes H=0. -/
theorem reachable (h : H*sep e 0 < 1) : ∃ t ≥ (0:ℝ), sep e t = 0 := by
  have hs : 0 < sep e 0 := by unfold sep; rw [e.start]; exact sub_pos.mpr e.order
  by_contra! hn
  have p (t : ℝ) (ht : 0 ≤ t) : 0 < sep e t := by
    by_contra! he
    obtain ⟨s,j,k⟩ := intermediate_value_Icc' ht
      (show ContinuousOn (sep e) (Icc 0 t) from fun x hx =>
        (gap e hx.1).continuousAt.continuousWithinAt)
      (show 0 ∈ Icc (sep e t) (sep e 0) from ⟨he,hs.le⟩)
    exact hn s j.1 k
  have bound (t : ℝ) (ht : 0 ≤ t) : sep e t ≤ sep e 0 := by
    have k := rise (w := fun s => -(exp (-H*s)*(sep e s-sep e 0))) ht (by
      intro s j
      refine ⟨_,(barrier e (sep e 0) j.1).neg, neg_nonneg.mpr ?_⟩
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        (by linarith [closing e j.1 (p _ j.1).le]))
    rw [sub_self,mul_zero,neg_zero,neg_nonneg] at k
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right k (exp_pos _))
  let d := 1-H*sep e 0
  have pd : 0 < d := sub_pos.mpr h
  let T := sep e 0/d
  have ht : 0 ≤ T := (div_pos hs pd).le
  have j := rise (w := fun s => -(sep e s+s*d)) ht (by
    intro s k
    refine ⟨_, ((gap e k.1).add ((hasDerivAt_id' s).mul_const d)).neg, ?_⟩
    unfold d
    linarith [closing e k.1 (p _ k.1).le,mul_le_mul_of_nonneg_left (bound s k.1) e.hh])
  have eq : T*d = sep e 0 := div_mul_cancel₀ _ pd.ne'
  linarith [p T ht]

theorem massless_limit {t : ℝ} (h : 0 < H) (z : Rays H 0 R) (ht : 0 ≤ t)
    (d : 1 ≤ H*sep z 0) : 0 < sep z t := by
  have g : flow H 0 R = H*R := by
    simp [flow,sqrt_sq (mul_pos h z.hr).le]
  exact unreachable z h (by rw [g]; linarith) ht

end Exterior

end
end ClockRadial
#print axioms ClockRadial.rise
#print axioms ClockRadial.absorb
#print axioms ClockRadial.layer_bound
#print axioms ClockRadial.low_force
#print axioms ClockRadial.strip
#print axioms ClockRadial.Interior.strengthen
#print axioms ClockRadial.Interior.lower
#print axioms ClockRadial.Interior.returns
#print axioms ClockRadial.Interior.grows
#print axioms ClockRadial.Interior.recruit
#print axioms ClockRadial.Interior.free
#print axioms ClockRadial.Interior.sample
#print axioms ClockRadial.Interior.patch
#print axioms ClockRadial.Exterior.constraint
#print axioms ClockRadial.Exterior.momentum
#print axioms ClockRadial.Exterior.same_stress
#print axioms ClockRadial.Exterior.shell_mass
#print axioms ClockRadial.Exterior.extra
#print axioms ClockRadial.Exterior.falls
#print axioms ClockRadial.Exterior.gap
#print axioms ClockRadial.Exterior.lag
#print axioms ClockRadial.Exterior.closing
#print axioms ClockRadial.Exterior.barrier
#print axioms ClockRadial.Exterior.unreachable
#print axioms ClockRadial.Exterior.reachable
#print axioms ClockRadial.Exterior.massless_limit
