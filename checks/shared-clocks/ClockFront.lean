import Mathlib

/-! Local phase field in a pre-existing 1+1 wave cone.
Cauchy data to strip assumptions is analytical. No asymptotics assumed. -/
namespace ClockFront
noncomputable section
open Set Filter Topology Real

structure Law where
  f : ℝ → ℝ
  F : ℝ → ℝ
  prim : ∀ x, HasDerivAt F (f x) x
  base : F 0 = 0
  fuel : ∀ x, 0 < x → 0 < F x
  range : ∀ x, 0 ≤ x → f x ∈ Icc 0 (1/4)
  flat : ∀ x, 1 ≤ x → f x = 0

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

theorem slopes {w d : ℝ → ℝ} {a b h : ℝ} (ab : a ≤ b)
    (dw : ∀ x ∈ Icc a b, HasDerivAt w (d x) x)
    (bound : ∀ x ∈ Icc a b, d x ∈ Icc 0 h) :
    w a ≤ w b ∧ w b-w a ≤ h*(b-a) := by
  refine ⟨rise ab (fun x hx => ⟨_,dw x hx,(bound x hx).1⟩),?_⟩
  have t := rise (w := fun x => h*x - w x) ab (by
    intro x hx
    refine ⟨_, ((hasDerivAt_id' x).const_mul h).sub (dw x hx), ?_⟩
    linarith [(bound x hx).2])
  linarith

theorem Law.mono (L : Law) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : L.F a ≤ L.F b :=
  rise hab fun x hx => ⟨_,L.prim x,(L.range x (ha.trans hx.1)).1⟩

/-- p=t+x, q=t−x for the right front. Reflect x for the left.
The far characteristic q=−1 is undisturbed. A positive tail enters
at each q>−1. The initial transverse derivative is bounded. -/
structure Edge (L : Law) (u : ℝ → ℝ → ℝ) where
  v : ℝ → ℝ → ℝ
  z : ℝ → ℝ → ℝ
  C : ℝ
  posC : 0 ≤ C
  nonneg : ∀ p q, 1 ≤ p → -1 ≤ q → 0 ≤ u p q
  zero : ∀ p, 1 ≤ p → u p (-1) = 0
  rest : ∀ p, 1 ≤ p → v p (-1) = 0
  seed : ∀ q, -1 < q → 0 < u 1 q
  start : ∀ q, -1 ≤ q → z 1 q ∈ Icc 0 ((1+C)/16)
  dp : ∀ p q, 1 ≤ p → -1 ≤ q → HasDerivAt (fun x => u x q) (v p q) p
  dq : ∀ p q, 1 ≤ p → -1 ≤ q → HasDerivAt (u p) (z p q) q
  dv : ∀ p q, 1 ≤ p → -1 ≤ q → HasDerivAt (v p) (L.f (u p q)/4) q
  dz : ∀ p q, 1 ≤ p → -1 ≤ q → HasDerivAt (fun x => z x q) (L.f (u p q)/4) p

namespace Edge
variable {L : Law} {u : ℝ → ℝ → ℝ} (e : Edge L u) {p q : ℝ}

theorem bounds (hp : 1 ≤ p) (hq : -1 ≤ q) :
    e.v p q ∈ Icc 0 ((q+1)/16) ∧ e.z p q ∈ Icc 0 ((p+e.C)/16) := by
  have s (x y : ℝ) (hx : 1 ≤ x) (hy : -1 ≤ y) : L.f (u x y)/4 ∈ Icc 0 (1/16) := by
    obtain ⟨h,k⟩ := L.range _ (e.nonneg _ _ hx hy)
    constructor <;> linarith
  have a := slopes (d := fun y => L.f (u p y)/4) hq
    (fun y h => e.dv p y hp h.1) (fun y h => s p y hp h.1)
  have b := slopes (w := fun x => e.z x q) (d := fun x => L.f (u x q)/4) hp
    (fun x h => e.dz x q h.1 hq) (fun x h => s x q h.1 hq)
  rw [e.rest _ hp] at a
  obtain ⟨g,h⟩ := e.start q hq
  exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩

include e in
theorem monoP {b : ℝ} (hp : 1 ≤ p) (hb : p ≤ b) (hq : -1 ≤ q) : u p q ≤ u b q :=
  rise (w := fun x => u x q) hb fun x h => ⟨_,e.dp x q (hp.trans h.1) hq,
    (e.bounds (hp.trans h.1) hq).1.1⟩

include e in
theorem monoQ {b : ℝ} (hp : 1 ≤ p) (hq : -1 ≤ q) (hb : q ≤ b) : u p q ≤ u p b :=
  rise (w := u p) hb fun y h => ⟨_,e.dq p y hp (hq.trans h.1),
    (e.bounds hp (hq.trans h.1)).2.1⟩

theorem launch (hp : 1 ≤ p) (hq : -1 ≤ q) :
    4*L.F (u p q) ≤ (p + e.C) * e.v p q := by
  have h := rise (w := fun y => (p+e.C)*e.v p y - 4*L.F (u p y)) hq (by
    intro y hy
    have a := (e.bounds hp hy.1).2.2
    have b := (L.range _ (e.nonneg p y hp hy.1)).1
    refine ⟨_, ((e.dv p y hp hy.1).const_mul (p+e.C)).sub
      (((L.prim _).comp y (e.dq p y hp hy.1)).const_mul 4), ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left a b])
  rw [e.rest _ hp,e.zero _ hp,L.base] at h
  linarith

theorem gain {b : ℝ} (hp : 1 ≤ p) (hb : p ≤ b) (hq : -1 ≤ q) :
    4*L.F (u p q)*(log (b+e.C) - log (p+e.C)) ≤ u b q - u p q := by
  have h := rise (w := fun x => u x q - 4*L.F (u p q)*log (x+e.C)) hb (by
    intro x hx
    have h1 := hp.trans hx.1
    have hc : 0 < x+e.C := by linarith [e.posC]
    have hf := L.mono (e.nonneg p q hp hq) (e.monoP hp hx.1 hq)
    refine ⟨_, (e.dp x q h1 hq).sub
      ((((hasDerivAt_id' x).add_const e.C).log hc.ne').const_mul (4*L.F (u p q))), ?_⟩
    rw [sub_nonneg, ← mul_div_assoc, div_le_iff₀ hc]
    linarith [e.launch h1 hq])
  linarith

include e in
theorem crosses (hq : -1 < q) (a : ℝ) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ p ≥ P, a ≤ u p q := by
  have b := L.fuel _ (e.seed q hq)
  let k := 4*L.F (u 1 q)
  have hk : 0 < k := by unfold k; positivity
  let r := a/k + log (1+e.C)
  refine ⟨max 1 (exp r), le_max_left _ _, fun p h => ?_⟩
  have hp := (le_max_left _ _).trans h
  have hc : 0 < p+e.C := by linarith [e.posC]
  have ht : r ≤ log (p+e.C) := by
    rw [← exp_le_exp, exp_log hc]
    linarith [(le_max_right _ _).trans h,e.posC]
  have hg : a/k ≤ log (p+e.C) - log (1+e.C) := by unfold r at ht; linarith
  rw [div_le_iff₀ hk] at hg
  have g := e.gain le_rfl hp hq.le
  unfold k at hg
  linarith [e.seed q hq]

theorem positive (hp : 1 ≤ p) (hq : -1 < q) : 0 < e.v p q := by
  have h := L.fuel _ ((e.seed q hq).trans_le (e.monoP le_rfl hp hq.le))
  have k : 0 < (p+e.C)*e.v p q := by linarith [e.launch hp hq.le]
  exact pos_of_mul_pos_right k (by linarith [e.posC])

theorem fades {δ : ℝ} (hd : 0 < δ) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ p ≥ P, ∀ q ≥ (-1:ℝ), e.v p q ∈ Icc 0 δ := by
  let y := 16*δ-1
  have hy : -1 < y := by unfold y; linarith
  obtain ⟨P,hP,h⟩ := e.crosses hy 1
  refine ⟨P,hP,fun p hp q hq => ⟨(e.bounds (hP.trans hp) hq).1.1,?_⟩⟩
  rcases le_total q y with ha|ha
  · have l := (e.bounds (hP.trans hp) hq).1.2
    unfold y at ha
    linarith
  have g := slopes (w := e.v p) (d := fun z => L.f (u p z)/4) (h := 0) ha
    (fun z hz => e.dv p z (hP.trans hp) (hy.le.trans hz.1)) (by
      intro z hz
      rw [L.flat _ ((h p hp).trans (e.monoQ (hP.trans hp) hy.le hz.1))]
      simp)
  have l := (e.bounds (hP.trans hp) hy.le).1.2
  unfold y at l
  linarith

include e in
theorem slow {δ : ℝ} (hd : 0 < δ) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ p ≥ P, ∀ b ≥ p, ∀ q ≥ (-1:ℝ), u b q - u p q ≤ δ*(b-p) := by
  obtain ⟨P,hP,h⟩ := e.fades hd
  refine ⟨P,hP,fun p hp b hb q hq => ?_⟩
  exact (slopes (w := fun x => u x q) (d := fun x => e.v x q) hb
    (fun x hx => e.dp x q ((hP.trans hp).trans hx.1) hq)
    (fun x hx => h x (hp.trans hx.1) q hq)).2


/-- Once a transverse coordinate has passed the plateau, the outgoing
derivative is unchanged along the remainder of that characteristic. -/
theorem plateau {y : ℝ} (hp : 1 ≤ p) (hy : -1 ≤ y) (hq : y ≤ q)
    (h : 1 ≤ u p y) : e.v p q = e.v p y := by
  have a := slopes (w := e.v p) (d := fun z => L.f (u p z)/4) (h := 0) hq
    (fun z hz => e.dv p z hp (hy.trans hz.1)) (by
      intro z hz
      rw [L.flat _ (h.trans (e.monoQ hp hy hz.1))]
      simp)
  linarith

theorem variation (lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |L.f b - L.f a| ≤ b-a)
    {a b d : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) (hd : 0 < d) :
    |e.v b (d-1) - e.v a (d-1)| ≤ (u b (d-1)-u a (d-1))*d/4 := by
  let y := d-1
  let D := u b y - u a y
  have h (z : ℝ) (hz : z ∈ Icc (-1) y) :
      |L.f (u b z) - L.f (u a z)| ≤ D := by
    apply (lip _ _ (e.nonneg _ _ ha hz.1) (e.monoP ha hb hz.1)).trans
    apply rise (w := fun s => u b s-u a s) hz.2
    intro s hs
    have k := hz.1.trans hs.1
    refine ⟨_, (e.dq b s (ha.trans hb) k).sub (e.dq a s ha k), sub_nonneg.mpr ?_⟩
    exact rise (w := fun x => e.z x s) hb (fun x hx =>
      ⟨_,e.dz x s (ha.trans hx.1) k,div_nonneg
        (L.range _ (e.nonneg _ _ (ha.trans hx.1) k)).1 (by norm_num)⟩)
  have hy : -1 < y := by unfold y; linarith
  let w := fun z => e.v b z - e.v a z
  have hw (z : ℝ) (hz : z ∈ Icc (-1) y) :
      HasDerivAt w (L.f (u b z)/4 - L.f (u a z)/4) z :=
    (e.dv b z (ha.trans hb) hz.1).sub (e.dv a z ha hz.1)
  obtain ⟨z,hz,hh⟩ := exists_deriv_eq_slope w hy
    (fun z hz => (hw z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hw z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
  rw [(hw z (Ioo_subset_Icc_self hz)).deriv] at hh
  have hw0 : w (-1) = 0 := by unfold w; rw [e.rest _ (ha.trans hb),e.rest _ ha,sub_zero]
  rw [hw0,sub_zero,show y - -1 = d by unfold y; ring,eq_div_iff hd.ne'] at hh
  change |w y| ≤ D*d/4
  rw [← hh, ← sub_div, abs_mul, abs_div, abs_of_pos hd, abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith [mul_le_mul_of_nonneg_right (h z (Ioo_subset_Icc_self hz)) hd.le]

/-- Two outgoing slopes become close relative to either of their
magnitudes, even though both magnitudes vanish. -/
theorem compare (lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |L.f b - L.f a| ≤ b-a)
    {a b d ε D : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) (hd : 0 < d)
    (hε : 0 < ε) (hs : b-a ≤ D) (hk : (1+ε)*D*d ≤ 4*ε) :
    |e.v b (d-1)-e.v a (d-1)| ≤ ε * min (e.v a (d-1)) (e.v b (d-1)) := by
  let y := d-1
  have hy : -1 < y := by unfold y; linarith
  have h0 := e.positive ha hy
  rcases hb.eq_or_lt with h|h
  · subst b
    rw [sub_self,abs_zero,min_self]
    exact (mul_pos hε h0).le
  obtain ⟨z,hz,g⟩ := exists_deriv_eq_slope (fun x => u x y) h
    (fun x hx => (e.dp x y (ha.trans hx.1) hy.le).continuousAt.continuousWithinAt)
    (fun x hx => (e.dp x y (ha.trans hx.1.le) hy.le).differentiableAt.differentiableWithinAt)
  rw [(e.dp z y (ha.trans hz.1.le) hy.le).deriv,eq_div_iff (sub_pos.mpr h).ne'] at g
  have hz0 := e.positive (ha.trans hz.1.le) hy
  let M := (u b y-u a y)*d/4
  have m : (1+ε)*M ≤ ε*e.v z y := by
    have a1 := mul_le_mul_of_nonneg_right hs hd.le
    rw [mul_assoc] at hk
    have a2 := (mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ 1+ε)).trans hk
    unfold M
    rw [← g]
    linarith [mul_le_mul_of_nonneg_right a2 hz0.le]
  have a0 : e.v z y - e.v a y ≤ M := by
    apply (le_abs_self _).trans
    apply (e.variation lip ha hz.1.le hd).trans
    unfold M
    have k := e.monoP (ha.trans hz.1.le) hz.2.le hy.le
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_right k _) hd.le) (by norm_num)
  have b0 : e.v z y - e.v b y ≤ M := by
    apply (le_abs_self _).trans
    rw [abs_sub_comm]
    apply (e.variation lip (ha.trans hz.1.le) hz.2.le hd).trans
    unfold M
    have k := e.monoP ha hz.1.le hy.le
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_left k _) hd.le) (by norm_num)
  apply (e.variation lip ha hb hd).trans
  change M ≤ ε*min (e.v a y) (e.v b y)
  rcases le_total (e.v a y) (e.v b y) with j|j
  · rw [min_eq_left j]
    linarith [mul_le_mul_of_nonneg_left a0 hε.le]
  · rw [min_eq_right j]
    linarith [mul_le_mul_of_nonneg_left b0 hε.le]

theorem near (lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |L.f b - L.f a| ≤ b-a)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 ≤ D) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ a ≥ P, ∀ b ≥ P, |b-a| ≤ D →
      ∀ x ≥ (1:ℝ), ∀ y ≥ (1:ℝ), |e.v b y - e.v a x| ≤ ε*e.v a x := by
  let d := ε/((1+ε)*(D+1))
  have hd : 0 < d := by unfold d; positivity
  have hh : (1+ε)*(D+1)*d = ε := by unfold d; field_simp
  have hy : d-1 ≤ 1 := by
    have f : d ≤ 1 := by
      unfold d
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hk : (1+ε)*D*d ≤ 4*ε := by nlinarith [mul_pos hε hd]
  have lo : -1 < d-1 := by linarith
  obtain ⟨P,hP,h⟩ := e.crosses lo 1
  refine ⟨P,hP,fun a ha b hb hs x hx y hq => ?_⟩
  rw [e.plateau (hP.trans hb) lo.le (hy.trans hq) (h _ hb),
    e.plateau (hP.trans ha) lo.le (hy.trans hx) (h _ ha)]
  rcases le_total a b with w|w
  · exact (e.compare lip (hP.trans ha) w hd hε (abs_le.mp hs).2 hk).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hε.le)
  rw [abs_sub_comm]
  rw [abs_sub_comm] at hs
  exact (e.compare lip (hP.trans hb) w hd hε (abs_le.mp hs).2 hk).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hε.le)

end Edge

variable {L : Law} {u : ℝ → ℝ → ℝ} (r : Edge L u) (l : Edge L (flip u))

def phase (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := u (t+x) (t-x)

theorem timelike {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    |r.v p q - l.v q p| < r.v p q + l.v q p := by
  have a := r.positive hp (show -1 < q by linarith)
  have b := l.positive hq (show -1 < p by linarith)
  rw [abs_lt]
  constructor <;> linarith

include r in
theorem turns (x a : ℝ) :
    ∃ T : ℝ, ∀ t ≥ T, a ≤ phase u t x := by
  obtain ⟨P,hP,h⟩ := r.crosses (q := 1) (by norm_num) a
  refine ⟨P+|x|, fun t ht => ?_⟩
  have hp : P ≤ t+x := by linarith [neg_le_abs x]
  exact (h _ hp).trans (r.monoQ (hP.trans hp) (by norm_num) (by linarith [le_abs_self x]))

theorem rate (x : ℝ) : Tendsto (fun t => r.v (t+x) (t-x) + l.v (t-x) (t+x)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro δ hd
  obtain ⟨P,hP,h⟩ := r.fades (show 0 < δ/3 by positivity)
  obtain ⟨Q,hQ,g⟩ := l.fades (show 0 < δ/3 by positivity)
  refine ⟨max P Q+|x|, fun t ht => ?_⟩
  have a : P ≤ t+x := by linarith [le_max_left P Q,neg_le_abs x]
  have b : Q ≤ t-x := by linarith [le_max_right P Q,le_abs_self x]
  obtain ⟨c,d⟩ := h _ a _ (show -1 ≤ t-x by linarith)
  obtain ⟨e,f⟩ := g _ b _ (show -1 ≤ t+x by linarith)
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith

/- The entire late square of fixed radius in the two null coordinates
has vanishing phase diameter. This controls any fixed spatial patch and
also any fixed shift in time. There is no reduction modulo a period. -/
include r l in
theorem patch {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ T : ℝ, ∀ t ≥ T, ∀ p ∈ Icc (t-R) (t+R), ∀ q ∈ Icc (t-R) (t+R),
      ∀ a ∈ Icc (t-R) (t+R), ∀ b ∈ Icc (t-R) (t+R), |u p q - u a b| < ε := by
  let δ := ε / (4*R+1)
  have hd : 0 < δ := by unfold δ; positivity
  have de : δ*(4*R+1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨P,hP,h⟩ := r.slow hd
  obtain ⟨Q,hQ,g⟩ := l.slow hd
  refine ⟨max P Q + R, fun t ht p hp q hq a ha b hb => ?_⟩
  have e1 : P ≤ t-R := by linarith [le_max_left P Q]
  have e2 : Q ≤ t-R := by linarith [le_max_right P Q]
  have lo : 1 ≤ t-R := hP.trans e1
  have le : t-R ≤ t+R := by linarith
  have j := h _ e1 _ le (t+R) (by linarith)
  have k := g _ e2 _ le (t-R) (by linarith)
  change u (t-R) (t+R) - u (t-R) (t-R) ≤ _ at k
  have w : u (t+R) (t+R) - u (t-R) (t-R) < ε := by linarith
  have z (i j : ℝ) (hi : i ∈ Icc (t-R) (t+R)) (hj : j ∈ Icc (t-R) (t+R)) :
      u i j ∈ Icc (u (t-R) (t-R)) (u (t+R) (t+R)) := by
    have n : -1 ≤ t-R := by linarith
    exact ⟨(r.monoP lo hi.1 n).trans (r.monoQ (lo.trans hi.1) n hj.1),
      (r.monoP (lo.trans hi.1) hi.2 (n.trans hj.1)).trans
        (r.monoQ (lo.trans le) (n.trans hj.1) hj.2)⟩
  obtain ⟨m,n⟩ := z p q hp hq
  obtain ⟨o,s⟩ := z a b ha hb
  rw [abs_lt]
  constructor <;> linarith

include r l in
theorem synchronise (x y : ℝ) :
    Tendsto (fun t => phase u t x - phase u t y) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro δ hd
  let R := max |x| |y|
  obtain ⟨T,h⟩ := patch r l (show 0 ≤ R from (abs_nonneg x).trans (le_max_left _ _)) hd
  obtain ⟨a,b⟩ := abs_le.mp (show |x| ≤ R from le_max_left _ _)
  obtain ⟨c,d⟩ := abs_le.mp (show |y| ≤ R from le_max_right _ _)
  refine ⟨T, fun t ht => ?_⟩
  rw [Real.dist_eq,sub_zero]
  apply h t ht <;> constructor <;> linarith

/-- In the wake, clock and spatial coordinates from the two
travelling phases have a positive conformal factor. -/
theorem cone {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (dt dx : ℝ) :
    let a := r.v p q
    let b := l.v q p
    0 < 4*a*b ∧
    (a*(dt+dx)+b*(dt-dx))^2 - (a*(dt+dx)-b*(dt-dx))^2 = 4*a*b*(dt^2-dx^2) := by
  have a := r.positive hp (show -1 < q by linarith)
  have b := l.positive hq (show -1 < p by linarith)
  exact ⟨by positivity,by ring⟩

/-- An odd compactly supported force with continuous first derivative. -/
def force (x : ℝ) := x * (max 0 (1-|x|))^2

theorem force_bound (x : ℝ) (hx : 0 ≤ x) : force x ∈ Icc 0 (1/4) := by
  unfold force
  rw [abs_of_nonneg hx]
  rcases le_total 1 x with h|h
  · rw [max_eq_left (by linarith)]
    norm_num
  rw [max_eq_right (by linarith)]
  have hh : x*(1-x) ≤ 1/4 := by nlinarith [sq_nonneg (x-1/2)]
  constructor
  · positivity
  · nlinarith [mul_le_mul_of_nonneg_left (show (1-x)^2 ≤ 1-x by nlinarith) hx]

theorem force_cont : Continuous force := by unfold force; fun_prop

def exampleLaw : Law where
  f := force
  F x := ∫ y in (0:ℝ)..x, force y
  prim x := intervalIntegral.integral_hasDerivAt_right (force_cont.intervalIntegrable _ _)
    force_cont.stronglyMeasurable.stronglyMeasurableAtFilter force_cont.continuousAt
  base := by simp
  fuel x hx := by
    apply intervalIntegral.integral_pos hx force_cont.continuousOn
      (fun y hy => (force_bound y hy.1.le).1)
    let d := min (x/2) (1/2)
    have hd : 0 < d := by unfold d; positivity
    have hk : d < 1 := by unfold d; linarith [min_le_right (x/2) (1/2)]
    refine ⟨d,⟨hd.le,by unfold d; linarith [min_le_left (x/2) (1/2)]⟩,?_⟩
    unfold force
    rw [abs_of_pos hd,max_eq_right (by linarith)]
    exact mul_pos hd (sq_pos_of_pos (by linarith))
  range := force_bound
  flat x hx := by
    unfold force
    rw [max_eq_left (by linarith [le_abs_self x])]
    ring

theorem released : exampleLaw.F 1 = 1/12 := by
  let w := fun x : ℝ => x^2/2 - 2*x^3/3 + x^4/4
  have h (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : HasDerivAt w (force x) x := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    have a := hasDerivAt_id' x
    unfold force
    rw [abs_of_nonneg hx.1,max_eq_right (sub_nonneg.mpr hx.2)]
    convert (((a.pow 2).div_const 2).sub (((a.pow 3).const_mul 2).div_const 3)).add
      ((a.pow 4).div_const 4) using 1
    ring
  change (∫ x in (0:ℝ)..1, force x) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (force_cont.intervalIntegrable _ _)]
  unfold w
  norm_num

/-- An odd solution has a permanent unmoving centre. -/
theorem no_common_direction (w : ℝ → ℝ → ℝ) (sym : ∀ t x, w t (-x) = -w t x) (t : ℝ) :
    w t 0 = 0 := by
  have h := sym t 0
  rw [neg_zero] at h
  linarith

theorem force_lip (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : |force b-force a| ≤ b-a := by
  have hb := ha.trans hab
  unfold force
  rw [abs_of_nonneg ha,abs_of_nonneg hb]
  rcases le_total 1 a with h|h
  · rw [max_eq_left (by linarith : 1-b ≤ 0),max_eq_left (by linarith : 1-a ≤ 0)]
    simpa using sub_nonneg.mpr hab
  rw [max_eq_right (by linarith : 0 ≤ 1-a)]
  rcases le_total 1 b with k|k
  · rw [max_eq_left (by linarith : 1-b ≤ 0)]
    have hl := mul_le_mul_of_nonneg_right h (sq_nonneg (1-a))
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg ha (sq_nonneg (1-a))]
  rw [max_eq_right (by linarith : 0 ≤ 1-b)]
  let z := 1-2*(a+b)+a^2+a*b+b^2
  have idn : b*(1-b)^2 - a*(1-a)^2 = (b-a)*z := by unfold z; ring
  have sz : |z| ≤ 1 := by
    unfold z
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (a-1),sq_nonneg (b-1),mul_nonneg ha hb]
    · nlinarith
  rw [idn,abs_mul,abs_of_nonneg (sub_nonneg.mpr hab)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hab) sz

def speed (s : Edge L u) (w : Edge L (flip u)) (t x : ℝ) :=
  s.v (t+x) (t-x) + w.v (t-x) (t+x)

/-- Agreement in ratios excludes spurious agreement by vanishing
speed alone. The same argument permits a bounded temporal offset. -/
theorem relative_rate (lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |L.f b - L.f a| ≤ b-a) (x y : ℝ) :
    Tendsto (fun t => speed r l t y / speed r l t x) atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have he : 0 < ε/2 := by positivity
  obtain ⟨P,hP,h⟩ := r.near lip he (abs_nonneg (y-x))
  obtain ⟨Q,hQ,g⟩ := l.near lip he (abs_nonneg (y-x))
  refine ⟨max P Q+|x|+|y|, fun t ht => ?_⟩
  have ap : P ≤ t+x := by linarith [le_max_left P Q,neg_le_abs x,abs_nonneg y]
  have aq : Q ≤ t-x := by linarith [le_max_right P Q,le_abs_self x,abs_nonneg y]
  have bp : P ≤ t+y := by linarith [le_max_left P Q,neg_le_abs y,abs_nonneg x]
  have bq : Q ≤ t-y := by linarith [le_max_right P Q,le_abs_self y,abs_nonneg x]
  have ar := h _ ap _ bp (by rw [show t+y-(t+x) = y-x by ring]) _
    (hQ.trans aq) _ (hQ.trans bq)
  have al := g _ aq _ bq (by rw [show t-y-(t-x) = x-y by ring,abs_sub_comm]) _
    (hP.trans ap) _ (hP.trans bp)
  have sp : 0 < speed r l t x := add_pos
    (r.positive (hP.trans ap) (by linarith)) (l.positive (hQ.trans aq) (by linarith))
  rw [Real.dist_eq, div_sub_one sp.ne',abs_div,abs_of_pos sp,div_lt_iff₀ sp]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right (show ε/2 < ε by linarith) sp)
  unfold speed
  rw [abs_le]
  obtain ⟨a,b⟩ := abs_le.mp ar
  obtain ⟨c,d⟩ := abs_le.mp al
  constructor <;> linarith

include r in
theorem along {a b c : ℝ} (ha : 1 ≤ a) (hb : a < b) (hc : 1 ≤ c) :
    u a c < u b c := by
  obtain ⟨z,hz,g⟩ := exists_deriv_eq_slope (fun x => u x c) hb
    (fun x hx => (r.dp x c (ha.trans hx.1) (by linarith)).continuousAt.continuousWithinAt)
    (fun x hx => (r.dp x c (ha.trans hx.1.le) (by linarith)).differentiableAt.differentiableWithinAt)
  have hc' : -1 < c := by linarith
  have h := r.positive (ha.trans hz.1.le) hc'
  rw [(r.dp _ _ (ha.trans hz.1.le) hc'.le).deriv] at g
  rw [g, lt_div_iff₀ (sub_pos.mpr hb),zero_mul] at h
  exact sub_pos.mp h

include r l in
theorem advance {a b c d : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hp : a ≤ b) (hq : c ≤ d) (h : a < b ∨ c < d) : u a c < u b d := by
  rcases h with h|h
  · exact (along r ha h hc).trans_le (r.monoQ (ha.trans hp) (by linarith) hq)
  exact (r.monoP ha hp (by linarith)).trans_lt (along l hc h (ha.trans hp))

include r l in
/-- One signed tick is crossed exactly once after entering the inner cone. -/
theorem tick (x T k : ℝ) (ht : 1+|x| ≤ T)
    (cont : Continuous (fun t => phase u t x)) (hk : phase u T x ≤ k) :
    ∃! t : ℝ, T ≤ t ∧ phase u t x = k := by
  obtain ⟨S,hS⟩ := turns r x k
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc (f := fun t => phase u t x)
    (le_max_left T S) cont.continuousOn
    (show k ∈ Icc (phase u T x) (phase u (max T S) x) from ⟨hk,hS _ (le_max_right _ _)⟩)
  have inc (a b : ℝ) (ha : T ≤ a) (hab : a < b) : phase u a x < phase u b x := by
    apply advance r l (by linarith [neg_le_abs x]) (by linarith [le_abs_self x])
      (by linarith) (by linarith) (Or.inl (by linarith))
  refine ⟨z,⟨hz.1,eq⟩,fun y hy => ?_⟩
  rcases lt_trichotomy y z with h|h|h
  · exact ((inc _ _ hy.1 h).ne (hy.2.trans eq.symm)).elim
  · exact h
  · exact ((inc _ _ hz.1 h).ne (eq.trans hy.2.symm)).elim

include r l in
/-- Distinct events sharing a level are spacelike separated. -/
theorem same_level {t s x y : ℝ} (ht : 1+|x| ≤ t) (hs : 1+|y| ≤ s)
    (hxy : x ≠ y) (h : phase u t x = phase u s y) : |s-t| < |y-x| := by
  have hi : 0 < |y-x| := abs_pos.mpr (sub_ne_zero.mpr hxy.symm)
  rw [abs_lt]
  have a := le_abs_self (y-x)
  have b := neg_le_abs (y-x)
  constructor
  · by_contra! z
    have k : phase u s y < phase u t x := by
      apply advance r l (by linarith [neg_le_abs y]) (by linarith [le_abs_self y])
        (by linarith) (by linarith)
      by_cases e : s+y < t+x
      · exact Or.inl e
      exact Or.inr (by linarith)
    exact k.ne h.symm
  · by_contra! z
    have k : phase u t x < phase u s y := by
      apply advance r l (by linarith [neg_le_abs x]) (by linarith [le_abs_self x])
        (by linarith) (by linarith)
      by_cases e : t+x < s+y
      · exact Or.inl e
      exact Or.inr (by linarith)
    exact k.ne h

end
end ClockFront
#print axioms ClockFront.rise
#print axioms ClockFront.slopes
#print axioms ClockFront.Law.mono
#print axioms ClockFront.Edge.bounds
#print axioms ClockFront.Edge.monoP
#print axioms ClockFront.Edge.monoQ
#print axioms ClockFront.Edge.launch
#print axioms ClockFront.Edge.gain
#print axioms ClockFront.Edge.crosses
#print axioms ClockFront.Edge.positive
#print axioms ClockFront.Edge.fades
#print axioms ClockFront.Edge.slow
#print axioms ClockFront.Edge.plateau
#print axioms ClockFront.Edge.variation
#print axioms ClockFront.Edge.compare
#print axioms ClockFront.Edge.near
#print axioms ClockFront.timelike
#print axioms ClockFront.turns
#print axioms ClockFront.rate
#print axioms ClockFront.patch
#print axioms ClockFront.synchronise
#print axioms ClockFront.cone
#print axioms ClockFront.force_bound
#print axioms ClockFront.force_cont
#print axioms ClockFront.released
#print axioms ClockFront.no_common_direction
#print axioms ClockFront.force_lip
#print axioms ClockFront.relative_rate
#print axioms ClockFront.along
#print axioms ClockFront.advance
#print axioms ClockFront.tick
#print axioms ClockFront.same_level
