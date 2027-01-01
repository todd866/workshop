import Mathlib

/-! Scalar and finite algebra for the phase readout in CLOCK_NOTCH.md.
The Gibbs construction and the asymptotic passage estimate are analytical. -/
namespace ClockNotch
noncomputable section

def label {R : Type*} [CommRing R] (x y z : R) := x+y-z+1

theorem rotate {R : Type*} [CommRing R] (x y z b : R) :
    label (x+b) (y+b) (z+b) = label x y z + b := by unfold label; ring

theorem complete_triple {R : Type*} [CommRing R] (x y h : R) :
    label x y (x+y+1-h) = h ∧
    label (h-x+y-1) x y = h ∧ label x (h-x+y-1) y = h := by
  unfold label
  constructor
  · ring
  constructor <;> ring

theorem matched {R : Type*} [CommRing R] (j h : R) :
    (j-1)+(j-1)+1-h = j-1 ↔ h = j := by
  constructor <;> intro he <;> linear_combination -he

theorem complement (p t : ℝ) (hp : p < 1) :
    (1-3*p+3*p^2-t)/(1-p)^3 = 1+(p^3-t)/(1-p)^3 := by
  have hh : 0 < 1-p := by linarith
  field_simp
  ring

def step (c x : ℝ) := 2*x^2-(1+c)*x^3

theorem readout (s q t : ℝ) (hs : 0 < s) (hu : s ≤ 1/3) :
    let p := s^2
    let r := (1-3*s)/(3*(1-s))
    (1+s)*(1-p)*(3*(1-r)*q^2-(2-3*r)*(1-3*p+3*p^2-t)*(q/(1-p))^3) =
      step ((p^3-t)/(1-p)^3) ((1+s)*q) := by
  have h1 : 0 < 1-s := by linarith
  have h2 : 0 < 1-s^2 := by nlinarith
  unfold step
  dsimp
  field_simp
  ring

theorem two_modes (p : ℝ) (hp : p < 1) :
    (p^3-p^2)/(1-p)^3 = -(p/(1-p))^2 ∧
    (p^3-0)/(1-p)^3 = (p/(1-p))^3 := by
  have hh : 0 < 1-p := by linarith
  constructor <;> field_simp <;> ring

theorem cooling (b w : ℝ) (hb : 8 ≤ b) (hw : 64*b^3 ≤ w) :
    b/(w+b) ≤ (1/b)^2/64 ∧ 1/(w+b) ≤ (1/b)^3/64 := by
  have hb' : 0 < b := by linarith
  have hw' : 0 < w := by linarith [show 0 < b^3 by positivity]
  constructor <;> field_simp <;> linarith

theorem start (s : ℝ) (hs : 0 < s) (hu : s ≤ 1/3) :
    1 ≤ (1+s)*(1-s^2) := by
  have hx : 0 < 1-s-s^2 := by nlinarith
  nlinarith [mul_pos hs hx]

theorem matched_floor (a x : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1/8)
    (hl : 1-a^2/64 ≤ x) (hu : x ≤ 4/3) : 1 ≤ step (-(a^2)) x := by
  unfold step
  have hx : 1/2 ≤ x := by nlinarith
  have hx' : 0 < x := by linarith
  have h3 : 1/8 ≤ x^3 := by
    nlinarith [mul_nonneg (show 0 ≤ x-1/2 by linarith) (show 0 ≤ x^2+x/2+1/4 by positivity)]
  have hf : 0 ≤ 1+x-x^2 := by nlinarith
  have hg : 1+x-x^2 ≤ 2 := by nlinarith [sq_nonneg (x-1/2)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) hf,
    mul_le_mul_of_nonneg_left hg (sq_nonneg a),
    mul_le_mul_of_nonneg_left h3 (sq_nonneg a), sq_nonneg a]

theorem propagate_floor (a m b e : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1/8)
    (hm : 1 ≤ m) (hm' : m ≤ 4/3) (h : 0 ≤ b) (hu : b ≤ 4/3)
    (he : 0 ≤ e) (hc : e ≤ a^2/64) :
    1 ≤ step (-(a^2)) ((1-e)*m+e*b) := by
  have hn : 0 ≤ 1-e := by nlinarith
  apply matched_floor a _ ha hb
  · nlinarith [mul_le_mul_of_nonneg_left hm hn, mul_nonneg he h]
  · nlinarith [mul_le_mul_of_nonneg_left hm' hn, mul_le_mul_of_nonneg_left hu he]

theorem divided_slope (x y c : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 4/3)
    (hy : 0 ≤ y) (hy' : y ≤ 4/3) (hc : 0 ≤ c) (hc' : c ≤ 1/512) :
    |2*(x+y)-(1+c)*(x^2+x*y+y^2)| ≤ 2 := by
  have hq : x^2+x*y+y^2 ≤ 2*(x+y) := by
    nlinarith [mul_le_mul_of_nonneg_left hx' hx, mul_le_mul_of_nonneg_left hy' hy,
      mul_le_mul_of_nonneg_left hx' hy, mul_le_mul_of_nonneg_left hy' hx]
  have hn : 0 ≤ x^2+x*y+y^2 := by positivity
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hc' hn]
  · nlinarith [mul_nonneg hc hn, sq_nonneg (x-y), sq_nonneg (x+y-4/3)]

theorem mix_bound (m x d c : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 4/3)
    (hx : 0 ≤ x) (hu : x ≤ 4/3) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1/512) :
    |step c ((1-d)*x+d*m)-step c x| ≤ 2*d*|m-x| := by
  let y := (1-d)*x+d*m
  have h1 := sub_nonneg.mpr hd'
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ≤ 4/3 := by
    unfold y
    nlinarith [mul_le_mul_of_nonneg_left hu h1, mul_le_mul_of_nonneg_left hm' hd]
  have he : step c y-step c x = (2*(x+y)-(1+c)*(x^2+x*y+y^2))*(d*(m-x)) := by
    unfold step y
    ring
  change |step c y-step c x| ≤ _
  rw [he, abs_mul, abs_mul, abs_of_nonneg hd, mul_assoc]
  exact mul_le_mul_of_nonneg_right (divided_slope _ _ _ hx hu hy hy' hc hc') (by positivity)

theorem drift (x c : ℝ) :
    x-step c x = x*(x-1)^2+c*x^3 := by unfold step; ring

theorem before (x y c : ℝ) (hx : 1/8 ≤ x) (hc : 0 ≤ c) (hc' : c ≤ 1/512)
    (hy : y ≤ step c x + 3*c/64) :
    ((x-1)^2+c)/16 ≤ x-y := by
  have h := drift x c
  have hn : 0 < x := by linarith
  by_cases ha : 1/2 ≤ x
  · have h3 : 1/8 ≤ x^3 := by
      nlinarith [mul_nonneg (show 0 ≤ x-1/2 by linarith) (show 0 ≤ x^2+x/2+1/4 by positivity)]
    linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg (x-1)),
      mul_le_mul_of_nonneg_left h3 hc, sq_nonneg (x-1)]
  · have hb : 1/4 ≤ (x-1)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (x-1)),
      show 0 ≤ c*x^3 by positivity]

theorem after (x m d c : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/8)
    (hm : 0 ≤ m) (hm' : m ≤ 4/3) (hd : 0 ≤ d) (hd' : d ≤ 1) (hc : 0 ≤ c) :
    step c ((1-d)*x+d*m) ≤ x/2+8*d^2 := by
  let z := (1-d)*x+d*m
  have h : 0 ≤ 1-d := by linarith
  have hz : 0 ≤ z := by unfold z; positivity
  have hu : z ≤ x+4*d/3 := by unfold z; nlinarith [mul_le_mul_of_nonneg_left hm' hd]
  change step c z ≤ _
  unfold step
  have hs : z^2 ≤ (x+4*d/3)^2 := by gcongr
  nlinarith [show 0 ≤ (1+c)*z^3 by positivity, sq_nonneg (x-4*d/3),
    mul_le_mul_of_nonneg_left hx' hx, sq_nonneg d]

theorem tail_bound (b : ℕ → ℝ) (d : ℝ) (hb : b 0 ≤ 1/8)
    (h : ∀ n, b (n+1) ≤ b n/2+8*d^2) (n : ℕ) :
    b n ≤ (1/2)^n/8+16*d^2 := by
  induction n with
  | zero => rw [pow_zero]; nlinarith [sq_nonneg d]
  | succ n ih => rw [pow_succ]; linarith [h n]

theorem hot (u : ℝ) (h : 1 ≤ u) (he : step 0 u = u) : u = 1 := by
  have hz := drift u 0
  rw [he] at hz
  have hp : 0 < u := by linarith
  by_contra hn
  have hq := mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  linarith

theorem coherence (p e d z : ℝ) (h : (1-p)*d=p*e) :
    (1-e)*z+d*(1-z) = p+(1-e-d)*(z-p) := by linear_combination h

theorem path (p e d : ℝ) (h : (1-p)*d=p*e) (z : ℕ → ℝ)
    (h0 : z 0=1) (hs : ∀ n, z (n+1) = (1-e)*z n+d*(1-z n)) (n : ℕ) :
    z n = p+(1-p)*(1-e-d)^n := by
  induction n with
  | zero => rw [h0, pow_zero]; ring
  | succ n ih => rw [hs, coherence p e d _ h, ih, pow_succ]; ring

theorem read_error (s m b P : ℝ) (hs : 0 < s) (hm : 1 ≤ m) (hb : 0 ≤ b)
    (hp : 1 ≤ P) :
    (1-m/(1+s))+(P-1)*b/(1+s) ≤ s/(1+s)+(P-1)*b := by
  have hh : 0 < 1+s := by linarith
  field_simp
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) hb) hs.le]

theorem reversible_gate (s t : Bool) : (s ^^ (s ^^ t)) = t := by
  cases s <;> cases t <;> rfl

theorem monotone_box (c x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 5/4)
    (hu : c ≤ 1/512) : step c x ≤ step c y := by
  have hy0 := hx.trans h
  have hx1 := h.trans hy
  have hp : 0 ≤ x^2+x*y+y^2 := by positivity
  have ht : x^2+x*y+y^2 ≤ 15/8*(x+y) := by
    nlinarith [mul_le_mul_of_nonneg_left hx1 hx, mul_le_mul_of_nonneg_left hy hy0,
      mul_le_mul_of_nonneg_left hy hx, mul_le_mul_of_nonneg_left hx1 hy0]
  have hq : 0 ≤ 2*(x+y)-(1+c)*(x^2+x*y+y^2) := by
    nlinarith [mul_le_mul_of_nonneg_right hu hp]
  unfold step
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) hq]

theorem floor_all (M B : ℕ → ℝ) (s a e : ℝ)
    (hs : 0 < s) (hu : s ≤ 1/3) (ha : 0 ≤ a) (hb : a ≤ 1/8)
    (he : 0 ≤ e) (hc : e ≤ a^2/64)
    (h0 : M 0 = (1+s)*(1-s^2)) (hm : ∀ n, M n ≤ 4/3)
    (h : ∀ n, 0 ≤ B n ∧ B n ≤ 4/3)
    (hr : ∀ n, M (n+1) = step (-(a^2)) ((1-e)*M n+e*B n))
    (n : ℕ) : 1 ≤ M n := by
  induction n with
  | zero => rw [h0]; exact start s hs hu
  | succ n ih =>
    rw [hr]
    exact propagate_floor _ _ _ _ ha hb ih (hm n) (h n).1 (h n).2 he hc

theorem cold_tail (m x : ℕ → ℝ) (d c : ℝ)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hu : c ≤ 1/512) (hcd : d ≤ c/64)
    (hm : ∀ n, 0 ≤ m n ∧ m n ≤ 4/3) (hx : ∀ n, 0 ≤ x n)
    (h0 : x 0 ≤ 1/8) (hr : ∀ n, x (n+1) = step c ((1-d)*x n+d*m n))
    (n : ℕ) : x n ≤ (1/2)^n/8+16*d^2 := by
  have h1 : d ≤ 1 := by linarith
  have hi : 8*d^2 ≤ 1/16 := by
    have hb : d ≤ 1/16 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hb hd]
  have hs (k : ℕ) (h : x k ≤ 1/8) : x (k+1) ≤ x k/2+8*d^2 := by
    rw [hr]
    exact after _ _ _ _ (hx k) h (hm k).1 (hm k).2 hd h1 hc
  have hl (k : ℕ) : x k ≤ 1/8 := by
    induction k with
    | zero => exact h0
    | succ k ih => linarith [hs k ih]
  exact tail_bound x d h0 (fun j => hs j (hl j)) n

theorem scaled_crossing (m x d c : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 4/3)
    (hx : 1/8 ≤ x) (hu : x ≤ 4/3) (hd : 0 ≤ d) (hd' : d ≤ c/64)
    (hc : 0 ≤ c) (hc' : c ≤ 1/512) :
    ((x-1)^2+c)/16 ≤ x-step c ((1-d)*x+d*m) := by
  have h1 : d ≤ 1 := by linarith
  have h2 : |m-x| ≤ 4/3 := by rw [abs_le]; constructor <;> linarith
  have h3 := (abs_le.mp (mix_bound m x d c hm hm' (by linarith) hu hd h1 hc hc')).2
  apply before _ _ _ hx hc hc'
  nlinarith [mul_le_mul_of_nonneg_left h2 hd]

theorem gate_weight (P marginal matchFail otherFail : ℝ)
    (hp : 1 < P)
    (he : marginal = (matchFail+(P-1)*otherFail)/P) :
    P*(1-marginal)/(P-1) = (P-matchFail-(P-1)*otherFail)/(P-1) := by
  have h : 0 < P := by linarith
  rw [he]
  field_simp
  ring

theorem agreement_example :
    (92386:ℝ)/100000 <
      1-2*(1-969759/1000000)-961^2/(64*960^2+1) := by norm_num

theorem contrast_example :
    (961:ℝ)/(960*32) < 3129/100000 := by norm_num

theorem common_shift {R : Type*} [CommRing R] (x y z a b c k : R) :
    label (x+k) (y+k) (z+k)-label (a+k) (b+k) (c+k) = label x y z-label a b c := by
  rw [rotate, rotate]
  ring

end
end ClockNotch

#print axioms ClockNotch.rotate
#print axioms ClockNotch.complete_triple
#print axioms ClockNotch.matched
#print axioms ClockNotch.complement
#print axioms ClockNotch.readout
#print axioms ClockNotch.two_modes
#print axioms ClockNotch.cooling
#print axioms ClockNotch.start
#print axioms ClockNotch.matched_floor
#print axioms ClockNotch.propagate_floor
#print axioms ClockNotch.divided_slope
#print axioms ClockNotch.mix_bound
#print axioms ClockNotch.drift
#print axioms ClockNotch.before
#print axioms ClockNotch.after
#print axioms ClockNotch.tail_bound
#print axioms ClockNotch.hot
#print axioms ClockNotch.coherence
#print axioms ClockNotch.path
#print axioms ClockNotch.read_error
#print axioms ClockNotch.reversible_gate
#print axioms ClockNotch.monotone_box
#print axioms ClockNotch.floor_all
#print axioms ClockNotch.cold_tail
#print axioms ClockNotch.scaled_crossing
#print axioms ClockNotch.gate_weight
#print axioms ClockNotch.agreement_example
#print axioms ClockNotch.contrast_example
#print axioms ClockNotch.common_shift
