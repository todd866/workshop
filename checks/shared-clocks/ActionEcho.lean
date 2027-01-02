import Mathlib
namespace ActionEcho
noncomputable section

theorem integrand_order (a b y : ℝ) (hab : a < b) (hb : b < 1/2)
    (hy : 1 ≤ y) (hz : y ≤ 2) :
    Real.sqrt (1-a) / (y-2*a) < Real.sqrt (1-b) / (y-2*b) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hp : 0 < 4*(1-a)*(1-b)-(2-y)^2 := by
    nlinarith [mul_pos (show 0 < 1/2-a by linarith) (show 0 < 1/2-b by linarith)]
  have sq : (Real.sqrt (1-a)*(y-2*b))^2 < (Real.sqrt (1-b)*(y-2*a))^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    nlinarith only [mul_pos (sub_pos.mpr hab) hp]
  have nn := mul_nonneg (Real.sqrt_nonneg (1-b)) (show 0 ≤ y-2*a by linarith)
  nlinarith

def ov (w d : ℝ) := max 0 (1-d/w)
def fidelity (w a b c : ℝ) :=
  (2 + ov w a + ov w b + ov w c + ov w (a+b) + ov w (b+c) + ov w (a+b+c))/8

-- Odd row (1,i,-i,-1)/2. Apply Cauchy to the two amplitudes
-- of the second factor after contracting with the first.
theorem productBound (x y u v : ℂ)
    (h : Complex.normSq x + Complex.normSq y = 1)
    (k : Complex.normSq u + Complex.normSq v = 1) :
    Complex.normSq ((x+Complex.I*y)*u + (-Complex.I*x-y)*v) / 4 ≤ 1/2 := by
  have h0 := Complex.normSq_nonneg
    (star (x+Complex.I*y)*v - star (-Complex.I*x-y)*u)
  have eq : Complex.normSq ((x+Complex.I*y)*u + (-Complex.I*x-y)*v) +
      Complex.normSq (star (x+Complex.I*y)*v - star (-Complex.I*x-y)*u) =
      2*(Complex.normSq x + Complex.normSq y)*(Complex.normSq u + Complex.normSq v) := by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring
  rw [h,k] at eq
  linarith only [eq,h0]

theorem narrow (a b c w : ℝ) (hw : 0 < w) (ha : w ≤ a) (hb : w ≤ b) (hc : w ≤ c) :
    fidelity w a b c = 1/4 := by
  have z (x : ℝ) (hx : w ≤ x) : ov w x = 0 :=
    max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hw).2 (by simpa)))
  unfold fidelity
  rw [z a ha,z b hb,z c hc,z (a+b) (by linarith),z (b+c) (by linarith),
    z (a+b+c) (by linarith)]
  norm_num

theorem monotone (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (w v : ℝ) (hw : 0 < w) (hv : w ≤ v) :
    fidelity w a b c ≤ fidelity v a b c := by
  have inc (x : ℝ) (hx : 0 ≤ x) : ov w x ≤ ov v x :=
    max_le_max le_rfl (sub_le_sub_left (div_le_div_of_nonneg_left hx hw hv) 1)
  unfold fidelity
  linarith [inc a ha,inc b hb,inc c hc,inc (a+b) (by linarith),
    inc (b+c) (by linarith),inc (a+b+c) (by linarith)]

theorem threshold (a b c w : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hw : 0 < w) (left : a+b ≤ (2*a+3*b+2*c)/3)
    (right : b+c ≤ (2*a+3*b+2*c)/3) :
    1/2 < fidelity w a b c ↔ (2*a+3*b+2*c)/3 < w := by
  let q := (2*a+3*b+2*c)/3
  have hq : 0 < q := by unfold q; positivity
  have mid (v : ℝ) (lo : q ≤ v) (hi : v ≤ a+b+c) :
      fidelity v a b c = (7-(2*a+3*b+2*c)/v)/8 := by
    have pos := hq.trans_le lo
    have z (x : ℝ) (hx : x ≤ v) : ov v x = 1-x/v :=
      max_eq_right (sub_nonneg.mpr ((div_le_iff₀ pos).2 (by simpa)))
    have cut : ov v (a+b+c) = 0 :=
      max_eq_left (sub_nonpos.mpr ((le_div_iff₀ pos).2 (by simpa)))
    change (2*a+3*b+2*c)/3 ≤ v at lo
    unfold fidelity
    rw [cut,z a (by linarith),z b (by linarith),z c (by linarith),
      z (a+b) (by linarith),z (b+c) (by linarith)]
    ring
  have top : q < a+b+c := by unfold q; linarith
  have base : fidelity q a b c = 1/2 := by
    rw [mid q le_rfl top.le]
    have eq : (2*a+3*b+2*c)/q = 3 := (div_eq_iff hq.ne').2 (by unfold q; ring)
    rw [eq]; norm_num
  constructor
  · intro h
    by_contra! h'
    exact (not_lt_of_ge ((monotone a b c ha.le hb.le hc.le w q hw h').trans base.le)) h
  · intro h
    let v := min w (a+b+c)
    have hv : q < v := lt_min h top
    apply lt_of_lt_of_le _ (monotone a b c ha.le hb.le hc.le v w (hq.trans hv) (min_le_left _ _))
    rw [mid v hv.le (min_le_right _ _)]
    have lt : (2*a+3*b+2*c)/v < 3 := (div_lt_iff₀ (hq.trans hv)).2 (by unfold q at hv; linarith)
    linarith
theorem deadline (r H K D q : ℝ) (hr : 0 < r) (hk : 0 < K) :
    (∃ w : ℝ, q < w ∧ r*(D+w) ≤ K*H/r) ↔ r^2*(D+q)/K < H := by
  rw [div_lt_iff₀ hk]
  constructor
  · rintro ⟨w,h,hw⟩
    rw [le_div_iff₀ hr] at hw
    nlinarith only [hw,mul_pos (sq_pos_of_pos hr) (sub_pos.mpr h)]
  · intro h
    refine ⟨H*K/r^2-D, ?_, ?_⟩
    · rw [lt_sub_iff_add_lt,lt_div_iff₀ (sq_pos_of_pos hr)]
      linarith
    · apply le_of_eq
      field_simp
      ring
end
end ActionEcho
