import Mathlib

/-! Finite differences and scalar certificates for CLOCK_ROOT.md.
The FLRW reduction, operator dynamics and norm estimates are analytic inputs. -/
namespace ClockRoot
open Set
noncomputable section

def alt (f : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [], x => f x
  | d :: ds, x => alt f ds x - alt f ds (x+d)

def Active (ds : List ℝ) := ∀ d ∈ ds, (0 : ℝ) < d

theorem active_tail {d : ℝ} {ds : List ℝ} (hd : Active (d :: ds)) : Active ds :=
  fun y hy => hd y (List.mem_cons_of_mem d hy)

theorem alt_scale (a : ℝ) (f : ℝ → ℝ) (ds : List ℝ) (x : ℝ) :
    alt (fun z => a * f z) ds x = a * alt f ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih => simp only [alt, ih, mul_sub]

theorem alt_sub (f g : ℝ → ℝ) (ds : List ℝ) (x : ℝ) :
    alt (fun z => f z - g z) ds x = alt f ds x - alt g ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih => simp only [alt, ih]; ring

theorem alt_shift (f : ℝ → ℝ) (d : ℝ) (ds : List ℝ) (x : ℝ) :
    alt (fun z => f (z+d)) ds x = alt f ds (x+d) := by
  induction ds generalizing x with
  | nil => rfl
  | cons e ds ih => simp only [alt, ih, add_right_comm x e d]

theorem parity_response (f : ℝ → ℝ) (d : ℝ) (ds : List ℝ) (x : ℝ) :
    alt (fun z => f (z+d) - f z) ds x = -alt f (d :: ds) x := by
  rw [alt_sub (fun z => f (z+d)) f, alt_shift, alt, neg_sub]

theorem alt_deriv {f g : ℝ → ℝ} (hf : ∀ x, 0 < x → HasDerivAt f (g x) x)
    {ds : List ℝ} (hd : Active ds) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (alt f ds) (alt g ds x) x := by
  induction ds generalizing x with
  | nil => exact hf x hx
  | cons d ds ih =>
    have ht := active_tail hd
    have hshift : HasDerivAt (fun y : ℝ => y+d) 1 x := (hasDerivAt_id' x).add_const d
    have hs : HasDerivAt (fun y => alt f ds (y+d)) (alt g ds (x+d)) x := by
      simpa only [Function.comp_def, mul_one] using
        (ih ht (add_pos hx (hd d (by simp)))).comp x hshift
    exact (ih ht hx).sub hs

theorem alt_power {ds : List ℝ} (hd : Active ds) (p : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (alt (fun z => z ^ p) ds)
      (p * alt (fun z => z ^ (p-1)) ds x) x := by
  rw [← alt_scale]
  exact alt_deriv (fun _ hz => Real.hasDerivAt_rpow_const (Or.inl hz.ne')) hd hx

theorem neg_power_pos {ds : List ℝ} (hd : Active ds) {p x : ℝ}
    (hp : p < 0) (hx : 0 < x) : 0 < alt (fun z => z ^ p) ds x := by
  induction ds generalizing p x with
  | nil => exact Real.rpow_pos_of_pos hx p
  | cons d ds ih =>
    have ht := active_tail hd
    have hi := hd d (by simp)
    have dec : StrictAntiOn (alt (fun z => z ^ p) ds) (Ioi 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
      · exact fun _ hz => (alt_power ht p hz).continuousAt.continuousWithinAt
      · intro z hz
        have hz' : 0 < z := interior_subset hz
        rw [(alt_power ht p hz').deriv]
        exact mul_neg_of_neg_of_pos hp (ih ht (show p - 1 < 0 by linarith) hz')
    exact sub_pos.mpr (dec hx (add_pos hx hi) (lt_add_of_pos_right _ hi))

theorem sqrt_response {d x : ℝ} {ds : List ℝ} (hd : 0 < d)
    (ht : Active ds) (hx : 0 < x) : 0 < -alt Real.sqrt (d :: ds) x := by
  have inc : StrictMonoOn (alt (fun z => z ^ (1/2 : ℝ)) ds) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · exact fun _ hz => (alt_power ht _ hz).continuousAt.continuousWithinAt
    · intro z hz
      have hz' : 0 < z := interior_subset hz
      rw [(alt_power ht _ hz').deriv]
      exact mul_pos (by norm_num) (neg_power_pos ht (by norm_num) hz')
  rw [show Real.sqrt = fun z : ℝ => z ^ (1/2 : ℝ) from funext Real.sqrt_eq_rpow,
    alt, neg_sub]
  exact sub_pos.mpr (inc hx (add_pos hx hd) (lt_add_of_pos_right _ hd))

theorem alt_const_head (a d x : ℝ) (ds : List ℝ) :
    alt (fun _ => a) (d :: ds) x = 0 := by
  induction ds generalizing d x with
  | nil => simp [alt]
  | cons e ds ih => rw [alt, ih, ih, sub_zero]

theorem affine_silent (a b d e x : ℝ) (ds : List ℝ) :
    -alt (fun z => a*z+b) (d :: e :: ds) x = 0 := by
  rw [← parity_response]
  have ha : (fun z : ℝ => a*(z+d)+b - (a*z+b)) = fun _ => a*d := by
    funext z
    ring
  rw [ha, alt_const_head]

theorem strict_loss {d e x : ℝ} {ds : List ℝ} (he : 0 < e) (hd : 0 < d)
    (ht : Active ds) (hx : 0 < x) :
    -alt Real.sqrt (e :: d :: ds) x < -alt Real.sqrt (d :: ds) x := by
  have h := sqrt_response hd ht (add_pos hx he)
  rw [alt]
  linarith

theorem curvature_sign {d x ν L ℏ κ : ℝ} {ds : List ℝ} (hd : 0 < d)
    (ht : Active ds) (hx : 0 < x) (hν : 0 < ν) (hL : 0 < L)
    (hh : 0 < ℏ) (hk : 0 < κ) :
    0 < κ / 6 * (2 * Real.sqrt 2 * ν * L / (ℏ * 2^ds.length)) *
        alt (fun z => Real.sqrt (z+d) - Real.sqrt z) ds x := by
  rw [parity_response]
  exact mul_pos (by positivity) (sqrt_response hd ht hx)

def q : ℝ := 2 * Real.sqrt 3 - 1 - Real.sqrt 5

theorem phase_coefficient : -alt Real.sqrt [2,2] 1 = q := by
  norm_num [alt, q]
  ring

theorem root_ranges :
    1.73205 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1.73206 ∧
    2.23606 ≤ Real.sqrt 5 ∧ Real.sqrt 5 ≤ 2.23607 := by
  have a := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have b := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have c := Real.sqrt_nonneg 3
  have d := Real.sqrt_nonneg 5
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem q_bounds : 0.228 ≤ q ∧ q ≤ 0.2281 := by
  obtain ⟨a,b,c,d⟩ := root_ranges
  unfold q
  constructor <;> linarith

theorem phase_band {lam : ℝ} (lo : 43 * Real.pi ≤ lam) (hi : lam ≤ 45 * Real.pi) :
    |lam / 10 * q - Real.pi| ≤ 0.1 := by
  obtain ⟨a,b⟩ := q_bounds
  have hpi := Real.pi_pos
  have h := Real.pi_lt_d2
  have hl : 0 < lam := by linarith
  have hlq := mul_le_mul_of_nonneg_left a hl.le
  have huq := mul_le_mul_of_nonneg_left b hl.le
  rw [abs_le]
  constructor <;> linarith

theorem log_span : 2 * Real.log (21/20) ≤ 0.1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 21/20 by norm_num)]

theorem squeeze_square {u v : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2) :
    3/4 + (u^2 + v^2)/16 ≤ (5:ℝ)/4 := by
  rw [abs_le] at hu hv
  nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hu.1),
    mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hv.1)]

theorem squeeze_error {e : ℝ} (h : e ≤ 2 * Real.log (21/20) * (Real.sqrt 5/2)) :
    e ≤ 0.112 := by
  have a := mul_le_mul_of_nonneg_right log_span (show 0 ≤ Real.sqrt 5 / 2 by positivity)
  linarith [root_ranges.2.2.2]

theorem bell_overlap {D r : ℝ} (hr : 1 - D^2/2 ≤ r) {b : ℝ}
    (hd : |D| ≤ b) (hb : b ≤ 1) : (1 - b^2/2)^2 ≤ r^2 := by
  have hp := abs_nonneg D
  have hl : 0 ≤ b := hp.trans hd
  have hs : D^2 ≤ b^2 := by nlinarith [sq_abs D]
  have hn : 0 ≤ 1 - b^2/2 := by nlinarith
  exact pow_le_pow_left₀ hn (by linarith) 2

theorem calibrated {D r e lam : ℝ} (lo : 43 * Real.pi ≤ lam)
    (hi : lam ≤ 45 * Real.pi) (he : e ≤ 2 * Real.log (21/20) * (Real.sqrt 5/2))
    (hd : |D| ≤ e + |lam / 10 * q - Real.pi|/2) (hr : 1 - D^2/2 ≤ r) :
    0.97 < r^2 := by
  have hb : |D| ≤ 0.162 := by linarith [squeeze_error he, phase_band lo hi]
  have h := bell_overlap hr hb (by norm_num)
  linarith

theorem phase_variance :
    ((Real.sqrt 3 - 1)^2 + (Real.sqrt 5 - Real.sqrt 3)^2)/4 ≤ (0.45:ℝ)^2 := by
  obtain ⟨a,b,c,d⟩ := root_ranges
  have h1 : (Real.sqrt 3 - 1)^2 ≤ (0.733:ℝ)^2 := by
    apply pow_le_pow_left₀ <;> linarith
  have h2 : (Real.sqrt 5 - Real.sqrt 3)^2 ≤ (0.505:ℝ)^2 := by
    apply pow_le_pow_left₀ <;> linarith
  linarith

theorem detuning {t : ℝ} (ht : |t| ≤ Real.pi / (10*q)) : |t| ≤ 1.4 := by
  have hq := q_bounds.1
  apply ht.trans
  rw [div_le_iff₀ (by linarith : 0 < 10*q)]
  linarith [Real.pi_lt_d2]

theorem fixed_witness {D r e t : ℝ} (ht : |t| ≤ Real.pi / (10*q))
    (he : e ≤ 2 * Real.log (21/20) * (Real.sqrt 5/2))
    (hd : |D| ≤ e + 0.45 * |t|) (hr : 1 - D^2/2 ≤ r) : 0.52 < r^2 := by
  have hb : |D| ≤ 0.742 := by linarith [squeeze_error he, detuning ht]
  have h := bell_overlap hr hb (by norm_num)
  linarith

/-- Positivity at every order, including order zero, on the positive ray. -/
def PosDiff (f : ℝ → ℝ) :=
  ∀ ds, Active ds → ∀ x, 0 < x → 0 < alt f ds x

theorem alt_add (f g : ℝ → ℝ) (ds : List ℝ) (x : ℝ) :
    alt (fun z => f z + g z) ds x = alt f ds x + alt g ds x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih => simp only [alt, ih]; ring

theorem pos_shift {f : ℝ → ℝ} (hf : PosDiff f) {d : ℝ} (hd : 0 < d) :
    PosDiff (fun z => f (z+d)) := by
  intro ds ht x hx
  rw [alt_shift]
  exact hf ds ht _ (add_pos hx hd)

theorem pos_minus {f : ℝ → ℝ} (hf : PosDiff f) {d : ℝ} (hd : 0 < d) :
    PosDiff (fun z => f z - f (z+d)) := by
  intro ds ht x hx
  have ha : Active (d :: ds) := by
    intro e he
    rcases List.mem_cons.mp he with rfl|h
    · exact hd
    · exact ht e h
  rw [alt_sub f (fun z => f (z+d)), alt_shift]
  exact hf (d :: ds) ha x hx

theorem pos_product {f g : ℝ → ℝ} (hf : PosDiff f) (hg : PosDiff g) :
    PosDiff (fun z => f z * g z) := by
  intro ds
  induction ds generalizing f g with
  | nil => exact fun ht x hx => mul_pos (hf [] ht x hx) (hg [] ht x hx)
  | cons d ds ih =>
    intro h x hx
    have hd := h d (by simp)
    have ht := active_tail h
    have eq : (fun z => f z*g z - f (z+d)*g (z+d)) =
        (fun z => f z*(g z-g (z+d)) + (f z-f (z+d))*g (z+d)) := by
      funext z
      ring
    rw [alt, ← alt_shift (fun z => f z * g z) d ds x,
      ← alt_sub, eq, alt_add (fun z => f z*(g z-g (z+d)))
        (fun z => (f z-f (z+d))*g (z+d))]
    exact add_pos (ih hf (pos_minus hg hd) ht x hx)
      (ih (pos_minus hf hd) (pos_shift hg hd) ht x hx)

def gap (d x : ℝ) := Real.sqrt (x+d) - Real.sqrt x
def contrast (d x : ℝ) := (gap d x)^2 - (gap d (x+d))^2

theorem gap_pos {d : ℝ} (hd : 0 < d) : PosDiff (gap d) := by
  intro ds ht x hx
  unfold gap
  rw [parity_response]
  exact sqrt_response hd ht hx

theorem contrast_pos {d : ℝ} (hd : 0 < d) : PosDiff (contrast d) :=
  pos_minus (f := fun z => (gap d z)^2)
    (by simpa only [sq] using pos_product (gap_pos hd) (gap_pos hd)) hd

theorem fourth_order {ν α κ x : ℝ} {ds : List ℝ} (hv : 0 < ν) (ha : 0 < α)
    (hk : 0 < κ) (ht : Active ds) (hx : 0 < x) :
    0 < κ / 6 * (α^2 * ν / 2^ds.length) * alt (contrast (4*ν)) ds x := by
  exact mul_pos (by positivity) (contrast_pos (by positivity) ds ht x hx)

theorem phase_link : contrast 2 1 = q * (Real.sqrt 5 - 1) := by
  norm_num [contrast, gap, q]
  ring

theorem two_paths (d α lo hi : ℝ) :
    2 * α^2 * (d * lo^2 * (1/8) - d * hi^2 * (1/8)) =
      α^2 * (d/4) * (lo^2 - hi^2) := by ring

/-- A nonzero two-by-two minor obstructs a product across a cut. -/
theorem cut_product (a b c d : ℂ) :
    (a*c)*(b*d) - (a*d)*(b*c) = 0 := by ring

theorem vacuum_gap {x d e : ℝ} (hx : 0 < x) (hd : 0 < d) (he : 0 < e) :
    0 < Real.sqrt (x+d) + Real.sqrt (x+e) - Real.sqrt x - Real.sqrt (x+d+e) := by
  have h := sqrt_response hd (ds := [e]) (by
    intro z hz
    simp only [List.mem_singleton] at hz
    exact hz.symm ▸ he) hx
  simp only [alt] at h
  linarith

theorem cubic_minor {x d e α : ℝ} (hx : 0 < x) (hd : 0 < d) (he : 0 < e)
    (ha : 0 < α) :
    0 < α * (Real.sqrt (x+d) + Real.sqrt (x+e) - Real.sqrt x - Real.sqrt (x+d+e)) / 24 :=
  div_pos (mul_pos ha (vacuum_gap hx hd he)) (by norm_num)

theorem minor_source (f g h k z w : ℝ) :
    (g+h)*w - (f+k)*z = (g+h-f-k)*w - (f+k)*(z-w) := by ring

theorem cosine_floor {t : ℝ} (ht : |t| ≤ 2/3) : 3/4 ≤ Real.cos t := by
  have hh : t^2 ≤ (2/3:ℝ)^2 := by nlinarith [sq_abs t, abs_nonneg t]
  nlinarith [(Real.one_sub_sq_div_two_le_cos : 1 - t^2/2 ≤ Real.cos t)]

theorem tail_bound {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1/10) :
    16/(1-4*x^2) + 4/(8*(1-4*x^2)) + (3/4)*8/(1-4*x^2) +
      64*x^2/(1-4*x^2)^2 ≤ 25 := by
  have h : 0.96 ≤ 1 - 4*x^2 := by nlinarith
  have h2 : 0.96^2 ≤ (1 - 4*x^2)^2 := pow_le_pow_left₀ (by norm_num) h 2
  have hp : 0 < 1 - 4*x^2 := by linarith
  have ha : 16/(1-4*x^2) ≤ 16.67 := by rw [div_le_iff₀ hp]; linarith
  have hb : 4/(8*(1-4*x^2)) ≤ 0.53 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hc : (3/4)*8/(1-4*x^2) ≤ 6.25 := by rw [div_le_iff₀ hp]; linarith
  have hd : 64*x^2/(1-4*x^2)^2 ≤ 0.70 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem finite_vacuum {x lam y : ℝ} (hx : 0 < x) (hs : x ≤ lam/8000)
    (hy : lam*q*x^3/32 - 25*x^4 ≤ y) : 0 < lam*x^3/250 ∧ lam*x^3/250 ≤ y := by
  have hl : 0 < lam := by linarith
  constructor
  · positivity
  · have a := mul_le_mul_of_nonneg_right q_bounds.1 (show 0 ≤ lam*x^3 by positivity)
    have b := mul_le_mul_of_nonneg_right hs (show 0 ≤ x^3 by positivity)
    linarith

end
end ClockRoot

#print axioms ClockRoot.active_tail
#print axioms ClockRoot.alt_scale
#print axioms ClockRoot.alt_sub
#print axioms ClockRoot.alt_shift
#print axioms ClockRoot.parity_response
#print axioms ClockRoot.alt_deriv
#print axioms ClockRoot.alt_power
#print axioms ClockRoot.neg_power_pos
#print axioms ClockRoot.sqrt_response
#print axioms ClockRoot.alt_const_head
#print axioms ClockRoot.affine_silent
#print axioms ClockRoot.strict_loss
#print axioms ClockRoot.curvature_sign
#print axioms ClockRoot.phase_coefficient
#print axioms ClockRoot.root_ranges
#print axioms ClockRoot.q_bounds
#print axioms ClockRoot.phase_band
#print axioms ClockRoot.log_span
#print axioms ClockRoot.squeeze_square
#print axioms ClockRoot.squeeze_error
#print axioms ClockRoot.bell_overlap
#print axioms ClockRoot.calibrated
#print axioms ClockRoot.phase_variance
#print axioms ClockRoot.detuning
#print axioms ClockRoot.fixed_witness
#print axioms ClockRoot.alt_add
#print axioms ClockRoot.pos_shift
#print axioms ClockRoot.pos_minus
#print axioms ClockRoot.pos_product
#print axioms ClockRoot.gap_pos
#print axioms ClockRoot.contrast_pos
#print axioms ClockRoot.fourth_order
#print axioms ClockRoot.phase_link
#print axioms ClockRoot.two_paths
#print axioms ClockRoot.cut_product
#print axioms ClockRoot.vacuum_gap
#print axioms ClockRoot.cubic_minor
#print axioms ClockRoot.minor_source
#print axioms ClockRoot.cosine_floor
#print axioms ClockRoot.tail_bound
#print axioms ClockRoot.finite_vacuum
