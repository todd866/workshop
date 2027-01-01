import Mathlib

/-! Algebraic and finite certificates for CLOCK_ASSEMBLY.md.
The statistical ensemble, large deviation principle and analytic
Bessel identities are inputs. No global phase is specified. -/

namespace ClockAssembly
noncomputable section
open Finset Real

def leg (k s x : ℝ) := 1 + k*s*x

theorem born (k s x : ℝ) :
    (1+x)/2*(1+k*s)+(1-x)/2*(1-k*s) = leg k s x := by
  unfold leg; ring

theorem split (k x y : ℝ) :
    (leg k 1 x * leg k 1 y + leg k 1 x * leg k (-1) y +
      leg k (-1) x * leg k 1 y + leg k (-1) x * leg k (-1) y)/4 = 1 := by
  unfold leg; ring

theorem reuse (k x y : ℝ) :
    (leg k 1 x * leg k 1 y + leg k (-1) x * leg k (-1) y)/2 =
      1 + k^2*x*y := by unfold leg; ring

/-- Projecting two unit vectors on the same uniform phase has this
second moment. A quarter-turn pair has exactly the same moment. -/
theorem bridge (a b p k q : ℝ) :
    (1-q)+q*(1+k^2*(cos (a-p)*cos (b-p)+sin (a-p)*sin (b-p))/2) =
      1 + q*k^2/2*cos (a-b) := by
  rw [← cos_sub, sub_sub_sub_cancel_right]; ring

theorem endpoint_average {V : Type*} (s : Finset V) (θ : V → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, cos (θ i - θ j) =
    (∑ i ∈ s, cos (θ i))^2 + (∑ i ∈ s, sin (θ i))^2 := by
  simp_rw [cos_sub, sum_add_distrib, ← mul_sum, ← sum_mul, sq]

theorem remove_self {n : ℝ} (hn : 1 < n) (r a : ℝ) :
    (n^2*r-n)/(n*(n-1)) = (n*r-1)/(n-1) ∧
    1+a*((n*r-1)/(n-1)) = (1-a/(n-1)) + (a*n/(n-1))*r := by
  have h : 0 < n := by linarith
  have h' : 0 < n-1 := by linarith
  constructor
  · field_simp
  · field_simp; ring

def share (q b x : ℝ) := q*(1+b*x)/(1+q*b*x)

theorem more_reuse {q b x : ℝ} (hq : 0 < q) (hq' : q < 1) (hb : 0 < b)
    (hx : 0 ≤ x) : q < share q b x ↔ 0 < x := by
  unfold share
  rw [lt_div_iff₀ (by positivity)]
  constructor
  · intro ht
    exact hx.lt_of_ne (fun e => by rw [← e] at ht; simp at ht)
  · intro h
    linarith [mul_pos (mul_pos (mul_pos hq hb) (sub_pos.mpr hq')) h]

theorem reuse_ratio {q b x : ℝ} (h : 0 < 1+q*b*x) :
    share q b x = 1 - (1-q)/(1+q*b*x) := by
  unfold share; field_simp; ring

theorem fixed_count (q b x : ℝ) (m : ℕ) :
    q*(1+b*x)*(1+q*b*x)^m =
      (1+q*b*x)^(m+1) - (1-q)*(1+q*b*x)^m := by
  rw [pow_succ]; ring

theorem loop_gain (a xy yz zx : ℝ) :
    ((1+a*xy)*(1+a*yz)*(1+a*zx) + (1-a*xy)*(1-a*yz)*(1+a*zx) +
     (1-a*xy)*(1+a*yz)*(1-a*zx) + (1+a*xy)*(1-a*yz)*(1-a*zx))/4 =
      1+a^3*xy*yz*zx := by ring

theorem triangle (a : ℝ) (ha : 0 < a) : 1 < 1+a^3/4 := by
  linarith [show 0 < a^3 by positivity]

/-- No free-energy gain on a finite tree when its leaves can be
peeled off. This is one elimination, with the other factors fixed. -/
theorem leaf (w a x : ℝ) : (w*(1+a*x)+w*(1-a*x))/2=w := by ring

/-- Ordered response, with f the mean cosine and g the continuous
extension of f(h)/h to h=0. The thermodynamic pressure is p. -/
def slope (m a : ℝ) (f g : ℝ → ℝ) (h : ℝ) :=
  2*m*a*g h - 1 - a*(f h)^2

theorem slope_decreases {m a : ℝ} {f g : ℝ → ℝ}
    (hm : 0 < m) (ha : 0 < a)
    (hf : ∀ x, 0 ≤ x → 0 ≤ f x)
    (up : MonotoneOn f (Set.Ici 0)) (down : StrictAntiOn g (Set.Ici 0)) :
    StrictAntiOn (slope m a f g) (Set.Ici 0) := by
  intro x hx y hy hxy
  have h₁ := mul_lt_mul_of_pos_left (down hx hy hxy) (by positivity : 0 < 2*m*a)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf x hx) (up hx hy hxy.le) 2) ha.le
  unfold slope; linarith

theorem slope_start {m a : ℝ} {f g : ℝ → ℝ} (hf : f 0 = 0) (hg : g 0 = 1/2) :
    slope m a f g 0 = m*a-1 := by unfold slope; rw [hf,hg]; ring

theorem slope_end {m a h : ℝ} {f g : ℝ → ℝ} (ha : 0 < a)
    (hl : 2*m*a < h) (hg : h*g h = f h) (hb : f h ≤ 1) (hp : 0 < g h) :
    slope m a f g h < 0 := by
  unfold slope
  linarith [mul_lt_mul_of_pos_right hl hp, mul_nonneg ha.le (sq_nonneg (f h))]

/-- The sign of the pressure derivative follows from the slope. -/
theorem neg_left {x y : ℝ} (hx : 0 < x) : x*y < 0 ↔ y < 0 := by
  constructor
  · intro h
    by_contra! hn
    exact h.not_ge (mul_nonneg hx.le hn)
  · exact fun h => mul_neg_of_pos_of_neg hx h

theorem derivative_sign {m a h r g v : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hv : 0 < v) (hg : h*g = r) :
    let d := v * (2*m*a*r/(1+a*r^2)-h)
    let s := 2*m*a*g-1-a*r^2
    (0 < d ↔ 0 < s) ∧ (d < 0 ↔ s < 0) := by
  dsimp
  have hden : 0 < 1+a*r^2 := by positivity
  rw [mul_pos_iff_of_pos_left hv, neg_left hv,
      sub_pos, sub_neg, lt_div_iff₀ hden, div_lt_iff₀ hden, ← hg]
  have eq : 2*m*a*(h*g) - h*(1+a*(h*g)^2) = h*(2*m*a*g-1-a*(h*g)^2) := by ring
  constructor
  · rw [← sub_pos, eq, mul_pos_iff_of_pos_left hh]
  · rw [← sub_neg, eq, neg_left hh]

/-- Mean value comparisons on any subinterval. -/
def Follows (p s : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x < y → ∃ u, x < u ∧ u < y ∧
    (p x < p y ↔ 0 < s u) ∧ (p y < p x ↔ s u < 0)

theorem dispersed {p s : ℝ → ℝ} (hp : Follows p s)
    (down : StrictAntiOn s (Set.Ici 0)) (h : s 0 ≤ 0) :
    ∀ x, 0 < x → p x < p 0 := by
  intro x hx
  obtain ⟨u, hu, _, _, e⟩ := hp 0 x (le_refl _) hx
  exact e.mpr ((down (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu).trans_le h)

theorem assembled {p s : ℝ → ℝ} (hp : Follows p s)
    (down : StrictAntiOn s (Set.Ici 0)) (h : 0 < s 0)
    {b : ℝ} (hb : 0 < b) (hend : s b < 0) (hc : ContinuousOn s (Set.Icc 0 b)) :
    ∃ z, 0 < z ∧ s z = 0 ∧ p 0 < p z ∧
      ∀ x, 0 ≤ x → x ≠ z → p x < p z := by
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hb.le hc (show (0:ℝ) ∈ Set.Icc (s b) (s 0)
    from ⟨hend.le,h.le⟩)
  have pos : 0 < z := hz.1.lt_of_ne (fun e => by rw [← e] at he; linarith)
  have best : ∀ x, 0 ≤ x → x ≠ z → p x < p z := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with l|r
    · obtain ⟨u,hu,hu',e,_⟩ := hp x z hx l
      exact e.mpr (he ▸ down (Set.mem_Ici.mpr (hx.trans hu.le)) (Set.mem_Ici.mpr pos.le) hu')
    · obtain ⟨u,hu,_,_,e⟩ := hp z x pos.le r
      exact e.mpr (he ▸ down (Set.mem_Ici.mpr pos.le) (Set.mem_Ici.mpr (pos.le.trans hu.le)) hu)
  exact ⟨z,pos,he,best 0 le_rfl pos.ne,best⟩

theorem fee {c k F : ℝ} :
    1 < c/2 * ((1 / (1 + exp F))*k^2/2) ↔ 4*(1+exp F) < c*k^2 := by
  have hp : 0 < 1 + exp F := by positivity
  field_simp
  constructor <;> intro h <;> linarith

theorem example_fee (F : ℝ) :
    4*(1+exp F) < 16*(3/4) ↔ F < log 2 := by
  rw [lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 2)]
  constructor <;> intro h <;> linarith

theorem follows_deriv {p s : ℝ → ℝ}
    (hc : ContinuousOn p (Set.Ici 0))
    (hd : ∀ x, 0 < x → DifferentiableAt ℝ p x)
    (he : ∀ x, 0 < x → (0 < deriv p x ↔ 0 < s x) ∧ (deriv p x < 0 ↔ s x < 0)) :
    Follows p s := by
  intro x y hx hxy
  obtain ⟨u, hu, eq⟩ := exists_deriv_eq_slope p hxy
    (hc.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hx)))
    (fun z hz => (hd z (hx.trans_lt hz.1)).differentiableWithinAt)
  have link := he u (hx.trans_lt hu.1)
  rw [eq] at link
  refine ⟨u,hu.1,hu.2,?_⟩
  simpa [lt_div_iff₀ (sub_pos.mpr hxy), div_lt_iff₀ (sub_pos.mpr hxy)] using link

/-- Cross products from the positive series for I₀ and I₁/h.
An increasing likelihood ratio and decreasing coefficient ratio
give a strictly decreasing quotient. -/
theorem quotient_drop (s : Finset ℕ) (u v d : ℕ → ℝ)
    (hu : 0 < ∑ i ∈ s, u i) (hv : 0 < ∑ i ∈ s, v i)
    (terms : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (d i-d j)*(u i*v j-v i*u j))
    (strict : ∃ i ∈ s, ∃ j ∈ s, 0 < (d i-d j)*(u i*v j-v i*u j)) :
    (∑ i ∈ s, d i*v i)/(∑ i ∈ s, v i) < (∑ i ∈ s, d i*u i)/(∑ i ∈ s, u i) := by
  obtain ⟨i,hi,j,hj,h⟩ := strict
  have pos : 0 < ∑ a ∈ s, ∑ b ∈ s, (d a-d b)*(u a*v b-v a*u b) :=
    sum_pos' (fun a ha => sum_nonneg (terms a ha))
      ⟨i,hi,sum_pos' (terms i hi) ⟨j,hj,h⟩⟩
  have e (a b : ℕ) : (d a-d b)*(u a*v b-v a*u b) =
      d a*u a*v b - d a*v a*u b - u a*(d b*v b) + v a*(d b*u b) := by ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul] at pos
  rw [div_lt_div_iff₀ hv hu]
  linarith

/-- A finite-volume gain from fluctuating endpoint weights, independent
of saddle point arguments. a is the contrast and x the average cosine. -/
theorem excess_identity (a x : ℝ) (m : ℕ) :
    (1+a*x)^(m+1)-(1+a*x)^m =
    a*x + (a*x)^2*∑ j ∈ range m, (1+a*x)^j := by
  have h := geom_sum_mul (1+a*x) m
  rw [add_sub_cancel_left] at h
  rw [pow_succ]
  linear_combination -(a*x)*h

theorem excess_bound {a x : ℝ} {m : ℕ} (hm : 0 < m) (h : 0 ≤ 1+a*x) :
    a*x + (a*x)^2 ≤ (1+a*x)^(m+1)-(1+a*x)^m := by
  rw [excess_identity]
  have hs : (1:ℝ) ≤ ∑ j ∈ range m, (1+a*x)^j := by
    simpa using single_le_sum (f := fun j => (1+a*x)^j) (fun _ _ => pow_nonneg h _)
      (mem_range.mpr hm)
  exact add_le_add_right (le_mul_of_one_le_right (sq_nonneg _) hs) _

theorem adoption {q z w : ℝ} (hq : q < 1) (hz : 0 < z) (hw : w < z) :
    q < 1-(1-q)*w/z := by
  rw [lt_sub_comm, div_lt_iff₀ hz]
  exact mul_lt_mul_of_pos_left hw (sub_pos.mpr hq)


/-- The elementary comparisons used by a Metropolis sweep.
No master phase enters either transition. -/
theorem balance {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * min 1 (y/x) = y * min 1 (x/y) := by
  rw [mul_min_of_nonneg _ _ hx.le, mul_min_of_nonneg _ _ hy.le,
      mul_one, mul_one, mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hy.ne', min_comm]

theorem sweep (u : ℝ) (M : ℕ) : u^M * u^(2*M) = u^(3*M) := by
  rw [← pow_add]; congr 1; omega

theorem contraction {d : ℕ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ n, d (n+1) ≤ r*d n) (n : ℕ) : d n ≤ r^n * d 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (h n).trans (mul_le_mul_of_nonneg_left ih hr)

/-- Bounds for a random pair of stations with no separate timing label. -/
theorem cosine_price {l h r m v : ℝ}
    (hh : 0 ≤ h) (hp : 0 ≤ r) (hr : r ≤ 1) (hv : 0 ≤ v)
    (hcs : (l*m)^2 ≤ h*r*((1-v)/2)) : 2*l^2*m^2 ≤ h := by
  have hu := mul_le_mul_of_nonneg_left hr hh
  nlinarith [mul_nonneg (mul_nonneg hh hp) hv]

theorem concentration {h r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : h ≤ r*(h*r+2)) : h*(1-r) ≤ 1 := by
  apply le_of_mul_le_mul_right _ (show 0 < 1+r by positivity)
  nlinarith

theorem field_cost {a c h r : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hc : 0 ≤ c) (hr' : r ≤ 1)
    (he : h*(1+a*r^2) = c*a*r) : h*(1+a) ≤ c*a := by
  apply le_of_mul_le_mul_right _ (show 0 < 1+a*r^2 by positivity)
  have ht : 0 ≤ 1-a*r := by nlinarith
  have ht' := mul_nonneg (mul_nonneg hc ha.le)
    (mul_nonneg (sub_nonneg.mpr hr') ht)
  linear_combination (1+a)*he + ht'

/-- The integral estimate bounds S, the sum of fourth powers.
D is the sum of second-harmonic pair cosines. -/
theorem necessary {n S D u : ℝ} (hn : 0 < n) (hD : 0 ≤ D)
    (hs : S ≤ 4*u/3) (hη : 1/2 ≤ 2*S/(n+D)) : 9*n^2/128 ≤ 2*u^2 := by
  rw [le_div_iff₀ (by positivity)] at hη
  have h : 3*n ≤ 16*u := by linarith
  nlinarith [pow_le_pow_left₀ (by positivity) h 2]

theorem degree_floor {c a h n : ℝ} (ha : 0 < a)
    (hf : h*(1+a) ≤ c*a) (hn : 9*n^2/128 ≤ h) :
    9*n^2/128*(1+a)/a ≤ c := by
  rw [div_le_iff₀ ha]
  exact le_trans (mul_le_mul_of_nonneg_right hn (by positivity)) hf

theorem bank_floor {c : ℝ} (hf : 9*(600:ℝ)^2/128*(1+3/16)/(3/16) ≤ c) :
    160312.5 ≤ c := by norm_num at *; linarith

theorem harmonic_floor {l h r u : ℝ} (hl : 8*l^2 ≤ h) (hh : 0 < h)
    (hu : 1-u ≤ l^2*(1-r)) (hr : h*(1-r) ≤ 1) : 7/8 ≤ u := by
  nlinarith [mul_le_mul_of_nonneg_left hu hh.le, mul_le_mul_of_nonneg_left hr (sq_nonneg l)]

theorem sufficient {n S D : ℝ} (hn : 0 < n) (hD : 0 ≤ D) (hD' : D ≤ n)
    (hs : n*(7/8)^4 ≤ S) : 1/2 < 2*S/(n+D) := by
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- Coherent transport of a local carrier relative to a receiving
carrier. A common rescaling of gaps does not repair a mismatch. -/
def vis (s R : ℝ) := exp (-(s^2*(R-1)^2/2))

theorem visibility {s R : ℝ} (hs : 0 < s) :
    0 < vis s R ∧ vis s R ≤ 1 ∧ (vis s R = 1 ↔ R = 1) := by
  unfold vis
  refine ⟨exp_pos _, exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity)), ?_⟩
  rw [exp_eq_one_iff]
  simp [hs.ne', sub_eq_zero]

theorem reciprocal_load {D A B : ℝ} (hd : 0 < D) (ha : 0 < A) (hb : 0 < B) :
    (D*A/B)*(D*B/A) = D^2 ∧ (B/(D*A))*(D*A/B) = 1 := by
  constructor <;> field_simp

theorem retuning {D A B k : ℝ} (hk : 0 < k) :
    D*(k*A)/(k*B) = D*A/B := by rw [mul_left_comm, mul_div_mul_left _ _ hk.ne']

theorem receding_loss {D A B s : ℝ} (hd : 0 < D) (hu : D ≤ 1)
    (ha : 0 < A) (hb : 0 < B) :
    min (vis s (D*A/B)) (vis s (D*B/A)) ≤ vis s D := by
  have low (x : ℝ) (hx : x ≤ D) : vis s x ≤ vis s D := by
    apply exp_le_exp.mpr
    have h : (D-1)^2 ≤ (x-1)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg s)]
  rcases le_total A B with l|r
  · exact min_le_of_left_le (low _ ((div_le_iff₀ hb).mpr (mul_le_mul_of_nonneg_left l hd.le)))
  · exact min_le_of_right_le (low _ ((div_le_iff₀ ha).mpr (mul_le_mul_of_nonneg_left r hd.le)))

theorem phase_gauge (x y u v : ℝ) :
    cos (x-y-(u-v)) = cos ((x-u)-(y-v)) := by ring_nf

theorem route_penalty {a v u : ℝ} (ha : 0 < a) (hv : 0 < v) (hu : v < 1)
    (hc : u ≤ 1) : 1+a^2*v^2*u/2 < 1+a^2/2 := by
  have h := mul_lt_mul_of_pos_left (show v^2 < 1 by nlinarith) (sq_pos_of_pos ha)
  nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ a^2*v^2 by positivity)]

theorem triangle_shift {a v u : ℝ} (ha : 0 < a) (hv : 0 < v) (hb : v ≤ 1)
    (hc : u ≤ 1) : (1+a^3*v*u/4 = 1+a^3/4 ↔ v = 1 ∧ u = 1) := by
  constructor
  · intro h
    have he : v*u = 1 := by
      apply mul_left_cancel₀ (show a^3 ≠ 0 by positivity)
      linarith
    have hf : v = 1 := le_antisymm hb (by nlinarith)
    rw [hf, one_mul] at he
    exact ⟨hf, he⟩
  · rintro ⟨rfl,rfl⟩; ring

end
end ClockAssembly
#print axioms ClockAssembly.born
#print axioms ClockAssembly.split
#print axioms ClockAssembly.reuse
#print axioms ClockAssembly.bridge
#print axioms ClockAssembly.endpoint_average
#print axioms ClockAssembly.remove_self
#print axioms ClockAssembly.more_reuse
#print axioms ClockAssembly.reuse_ratio
#print axioms ClockAssembly.fixed_count
#print axioms ClockAssembly.loop_gain
#print axioms ClockAssembly.triangle
#print axioms ClockAssembly.leaf
#print axioms ClockAssembly.slope_decreases
#print axioms ClockAssembly.slope_start
#print axioms ClockAssembly.slope_end
#print axioms ClockAssembly.neg_left
#print axioms ClockAssembly.derivative_sign
#print axioms ClockAssembly.dispersed
#print axioms ClockAssembly.assembled
#print axioms ClockAssembly.fee
#print axioms ClockAssembly.example_fee
#print axioms ClockAssembly.follows_deriv
#print axioms ClockAssembly.quotient_drop
#print axioms ClockAssembly.excess_identity
#print axioms ClockAssembly.excess_bound
#print axioms ClockAssembly.adoption
#print axioms ClockAssembly.balance
#print axioms ClockAssembly.sweep
#print axioms ClockAssembly.contraction
#print axioms ClockAssembly.cosine_price
#print axioms ClockAssembly.concentration
#print axioms ClockAssembly.field_cost
#print axioms ClockAssembly.necessary
#print axioms ClockAssembly.degree_floor
#print axioms ClockAssembly.bank_floor
#print axioms ClockAssembly.harmonic_floor
#print axioms ClockAssembly.sufficient
#print axioms ClockAssembly.visibility
#print axioms ClockAssembly.reciprocal_load
#print axioms ClockAssembly.retuning
#print axioms ClockAssembly.receding_loss
#print axioms ClockAssembly.phase_gauge
#print axioms ClockAssembly.route_penalty
#print axioms ClockAssembly.triangle_shift
