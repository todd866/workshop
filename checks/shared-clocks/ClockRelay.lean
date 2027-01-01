import Mathlib

/-! Thermal pairing with an explicit finite exchange relay.
See CLOCK_RELAY.md for the Gibbs and stationary-spacetime inputs. -/

namespace ClockRelay
noncomputable section
open Real Finset

/-- At zero slow lapse take the ratio after cancelling all isolated
slow spins. d is half the mediator detuning, g is the fast exchange. -/
def factor (d g : ℝ) := cosh d + cosh (√(d^2+g^2))
def reference (d g : ℝ) :=
  (factor d g)^2 / (2*cosh d*(cosh d + cosh (√(d^2+2*g^2))))

theorem reduce_ratio {c u v : ℝ} (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (d g : ℝ) :
    (c * u * factor d g)^2 /
      ((c * (cosh d + cosh (√(d^2+2*g^2))) * v) * (c * (2*cosh d) * u^2 / v)) =
    reference d g := by
  unfold reference
  field_simp

theorem reference_pos (d g : ℝ) : 0 < reference d g := by
  unfold reference factor
  positivity

theorem resonant : 2 < reference 0 4 := by
  have e : exp 4 = exp 1 ^ 4 := by simp
  have h : 54 < exp 4 := by
    rw [e]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num)
      (by norm_num : (4:ℕ) ≠ 0))
  have hl : 27 < cosh 4 := by rw [cosh_eq]; linarith [exp_pos (-4)]
  have h₁ : √(32:ℝ) < 4+1.7 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h₂ : exp 2 < 7.4 := by
    rw [show exp 2 = exp 1 ^ 2 by simp]
    exact lt_trans (pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le
      (by norm_num : (2:ℕ) ≠ 0)) (by norm_num)
  have h₃ : exp 1.7 < 6 := by
    have g : exp 1.7 * exp 0.3 = exp 2 := by rw [← exp_add]; norm_num
    nlinarith [add_one_le_exp (0.3:ℝ), exp_pos 1.7]
  have h₄ : cosh (√(32:ℝ)) < 6*cosh 4 := by
    have k := exp_lt_exp.mpr h₁
    rw [exp_add] at k
    rw [cosh_eq, cosh_eq]
    have m := exp_lt_exp.mpr (neg_lt_neg (show 4 < √(32:ℝ) from lt_sqrt_of_sq_lt (by norm_num)))
    linarith [mul_lt_mul_of_pos_left h₃ (exp_pos 4), exp_pos (-4)]
  unfold reference factor
  rw [cosh_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0), zero_add, zero_add,
    sqrt_sq (by norm_num : (0:ℝ) ≤ 4), show (2:ℝ)*4^2=32 by norm_num]
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem upper_ratio : cosh (√(80:ℝ)) < 2.6*cosh 8 := by
  have h₁ : √(80:ℝ) < 8+0.95 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h₂ : exp 0.95 < 2.6 := by
    have e : exp 0.95 * exp 0.05 = exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_one_lt_d9, add_one_le_exp (0.05:ℝ), exp_pos 0.95]
  have h₃ := exp_lt_exp.mpr h₁
  rw [exp_add] at h₃
  have h₄ := exp_lt_exp.mpr (neg_lt_neg (show 8 < √(80:ℝ) from lt_sqrt_of_sq_lt (by norm_num)))
  rw [cosh_eq, cosh_eq]
  linarith [mul_lt_mul_of_pos_left h₂ (exp_pos 8), exp_pos (-8)]

theorem lower_ratio : 6*cosh 8 < cosh (√(96:ℝ)) := by
  have h : 8+1.797 < √(96:ℝ) := lt_sqrt_of_sq_lt (by norm_num)
  have h₁ : 6.02 < exp 1.797 := by
    have k := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.797) 9
    norm_num [sum_range_succ, Nat.factorial] at k
    linarith
  have h₂ : 300 < exp 8 := by
    rw [show exp 8 = exp 1 ^ 8 by simp]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num)
      (by norm_num : (8:ℕ) ≠ 0))
  have h₃ := exp_lt_exp.mpr h
  rw [exp_add] at h₃
  rw [cosh_eq, cosh_eq]
  linarith [mul_lt_mul_of_pos_left h₁ (exp_pos 8),
    exp_lt_exp.mpr (show (-8:ℝ) < 0 by norm_num), exp_zero, exp_pos (-(√(96:ℝ)))]

theorem detuned : reference 8 4 < 0.93 := by
  unfold reference factor
  rw [show (8:ℝ)^2+4^2 = 80 by norm_num, show (8:ℝ)^2+2*4^2 = 96 by norm_num,
    div_lt_iff₀ (by positivity)]
  have k : (cosh 8 + cosh (√(80:ℝ)))^2 < (3.6*cosh 8)^2 := by
    apply pow_lt_pow_left₀ _ (by positivity) (by norm_num)
    linarith only [upper_ratio]
  linarith only [k, mul_lt_mul_of_pos_left lower_ratio (cosh_pos 8), sq_pos_of_pos (cosh_pos 8)]

/-- s is the trace distance without the factor 1/2, d and e the two
relative entropies, and b the operator norm of the interaction term.
The Gibbs log ratio e is the reverse relative entropy if the cut
state has zero mean interaction. -/
theorem gibbs_cap {s d e b : ℝ}
    (hd : s^2/2 ≤ d) (he : s^2/2 ≤ e) (h : d+e ≤ b*s) :
    0 ≤ e ∧ e ≤ b^2/2 ∧ d ≤ b^2/2 := by
  refine ⟨by nlinarith, ?_, ?_⟩ <;> nlinarith [sq_nonneg (s-b)]

/-- The slow spin is decoupled in the baseline. Its gap is unchanged.
Each log increment is the reverse relative entropy of that cut. -/
theorem wiring_band {g p m l : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ (g*p)^2/2)
    (hl : 0 ≤ l) (hl' : l ≤ (√2*g*p)^2/2) :
    -(g*p)^2 ≤ 2*m-l ∧ 2*m-l ≤ (g*p)^2 := by
  rw [mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hl'
  constructor <;> nlinarith

theorem small_lapse {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/20) :
    (4*p)^2 ≤ 0.04 := by nlinarith

theorem small_exp {x : ℝ} (h : x ≤ 0.04) : exp x < 1.05 := by
  have e : exp x*exp (-x)=1 := by rw [← exp_add]; simp
  nlinarith [add_one_le_exp (-x), exp_pos x]

theorem opposite_preferences {p m l s t : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/20)
    (hm : 0 ≤ m) (hm' : m ≤ (4*p)^2/2)
    (hl : 0 ≤ l) (hl' : l ≤ (√2*4*p)^2/2)
    (hs : 0 ≤ s) (hs' : s ≤ (4*p)^2/2)
    (ht : 0 ≤ t) (ht' : t ≤ (√2*4*p)^2/2) :
    1 < reference 0 4 * exp (2*m-l) ∧ reference 8 4 * exp (2*s-t) < 1 := by
  have h := small_lapse hp hu
  have hi := (wiring_band hm hm' hl hl').1
  have lo := (wiring_band hs hs' ht ht').2
  constructor
  · have v := add_one_le_exp (2*m-l)
    nlinarith [mul_lt_mul_of_pos_right resonant (exp_pos (2*m-l))]
  · have v := small_exp (lo.trans h)
    linarith only [v, mul_lt_mul_of_pos_right detuned (exp_pos (2*s-t))]

/-- Two nearest-neighbour hops give a positive matrix entry between
endpoints in the one-excitation block of B I - H. -/
def chain (u v w g p : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![u,g,0; g,v,g*p; 0,g*p,w]

theorem two_hops (u v w g p : ℝ) :
    ((chain u v w g p)^2) 0 2 = g^2*p := by
  rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
  simp [chain]
  ring

/-- The interaction with both slow clocks has norm sqrt(2) times the
single exchange. Characteristic polynomial of the central three sites. -/
theorem star_polynomial (s x : ℝ) :
    Matrix.det (!![x,s,0; s,x,s; 0,s,x] : Matrix (Fin 3) (Fin 3) ℝ) =
      x*(x^2-2*s^2) := by
  rw [Matrix.det_fin_three]
  simp
  ring

/-- If a bounded observable has contrast ≥ c*p and zero mean on
the product state, Pinsker gives the lower end of the interval. -/
theorem quadratic_band {g p c w i d e s : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hw : c*p ≤ w) (hi : w^2/2 ≤ i) (hh : i ≤ d)
    (hd : s^2/2 ≤ d) (he : s^2/2 ≤ e) (h : d+e ≤ (g*p)*s) :
    c^2/2*p^2 ≤ i ∧ i ≤ g^2/2*p^2 := by
  have hw' := pow_le_pow_left₀ (mul_nonneg hc hp) hw 2
  have hu := (gibbs_cap hd he h).2.2
  constructor <;> linarith

theorem parallel_budget {g p c i n : ℝ} (hn : 0 ≤ n)
    (hi : c^2/2*p^2 ≤ i ∧ i ≤ g^2/2*p^2) :
    c^2/2*(n*p^2) ≤ n*i ∧ n*i ≤ g^2/2*(n*p^2) := by
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hi.1 hn,
    mul_le_mul_of_nonneg_left hi.2 hn]

theorem required_links {g p c n i : ℝ} (hg : 0 < g) (hp : 0 < p)
    (hi : n*i ≤ g^2/2*(n*p^2)) (ht : c ≤ n*i) :
    (2*c)/(g^2*p^2) ≤ n := by
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem enough_links {k p c n i : ℝ} (hk : 0 < k) (hp : 0 < p)
    (hi : k^2/2*(n*p^2) ≤ n*i) (ht : (2*c)/(k^2*p^2) ≤ n) :
    c ≤ n*i := by
  rw [div_le_iff₀ (by positivity)] at ht
  linarith

/-- A and its reverse exchange have opposite free gaps. -/
theorem phase_balance (a b : ℝ) :
    (a-b)+(-a+b)=0 ∧ (a-b)-(-a+b)=2*(a-b) := by constructor <;> ring

/-- The ordered edge pairs split into reversed, identical, single
overlap of either orientation, and disjoint. -/
theorem overlap_count (n : ℝ) :
    1+1+2*(n-2)+2*(n-2)+(n-2)*(n-3)=n*(n-1) := by ring

def moment (n u v w : ℝ) :=
  n*(n-1)*((n-2)*(n-3)*w^2+(n-2)*(u+v)*w+u*v)

theorem variance_cap {n u v w : ℝ} (hn : 2 ≤ n)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v ≤ 1) (hw : 0 ≤ w) :
    moment n u v w - (n*(n-1)*w)^2 ≤ n*(n-1)*((n-2)*w+1/4) := by
  have h₁ : u*v ≤ 1/4 := by nlinarith [sq_nonneg (u-v)]
  have h₂ := mul_le_mul_of_nonneg_right h (show 0 ≤ (n-2)*w from
    mul_nonneg (by linarith) hw)
  have hi : (n-2)*(n-3)*w^2+(n-2)*(u+v)*w+u*v - n*(n-1)*w^2 ≤
      (n-2)*w+1/4 := by
    linarith only [h₁,h₂,mul_nonneg (show 0 ≤ 4*n-6 by linarith) (sq_nonneg w)]
  unfold moment
  linarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ n*(n-1) by nlinarith)]

theorem block_size {n P : ℝ} (hn : 2 ≤ n) (hp : n*(n-1) ≤ P) :
    n-2 ≤ √P := by
  exact le_sqrt_of_sq_le (by nlinarith)

theorem sum_caps {ι : Type*} (s : Finset ι) (p v : ι → ℝ) (P w : ℝ)
    (hP : ∑ i ∈ s, p i = P)
    (h : ∀ i ∈ s, v i ≤ p i*(√P*w+1/4)) :
    ∑ i ∈ s, v i ≤ P*(√P*w+1/4) := by
  apply (sum_le_sum h).trans
  rw [← sum_mul, hP]

theorem power_test {P w v : ℝ} (hp : 0 < P) (hw : 0 < w) (hs : 16 ≤ √P*w)
    (hv : v ≤ P*(√P*w+1/4)) : v/(P*w/2)^2 < 1/3 := by
  rw [div_lt_iff₀ (by positivity)]
  have h : 12*(√P*w+1/4) < (√P*w)^2 := by nlinarith
  rw [mul_pow, sq_sqrt hp.le] at h
  linarith only [hv, mul_lt_mul_of_pos_right h hp]

theorem collective_sufficient {P c p z : ℝ} (hP : 0 ≤ P) (hc : 0 < c)
    (hp : 0 < p) (hz : c*p ≤ 2*z) (hs : 4096/(c^4*p^4) ≤ P) : 16 ≤ √P*z^2 := by
  rw [div_le_iff₀ (by positivity)] at hs
  have hm : 16^2 ≤ (√P*z^2)^2 := by
    rw [mul_pow, sq_sqrt hP]
    linarith only [hs, mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ c*p) hz 4) hP]
  exact le_of_sq_le_sq hm (by positivity)

theorem block_necessary {b w g p d P : ℝ} (hb : 0 < b) (hw : 0 ≤ w)
    (hg : 0 < g) (hp : 0 < p) (hm : 0 ≤ P) (hc : w ≤ (g*p)^2/4)
    (hd : 2/9 ≤ d) (hu : d ≤ P*(w^2/b)) : 32*b/(9*g^4*p^4) ≤ P := by
  rw [div_le_iff₀ (by positivity)]
  have he : 2/9 ≤ P*w^2/b := by rw [mul_div_assoc]; exact hd.trans hu
  rw [le_div_iff₀ hb] at he
  linarith only [he,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hc 2) hm]

theorem collective_necessary {n g p d : ℝ} (hg : 0 < g) (hp : 0 < p)
    (hd : 2/9 ≤ d) (hu : d ≤ n*((g*p)^2/2)) : 4/(9*g^2*p^2) ≤ n := by
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Two identical proper-frequency detectors on the rotation axis.
All statements take the prescribed stationary redshift as input. -/
theorem axis_factor {r M a rp rm : ℝ} (h : rp+rm=2*M) (h' : rp*rm=a^2) :
    r^2-2*M*r+a^2=(r-rp)*(r-rm) := by
  rw [← h, ← h']
  ring

theorem link_budget_kerr {p r a rp rm g I n : ℝ} (hg : 0 < g)
    (hr : rp < r) (hh : rm ≤ rp) (hrp : 0 < rp)
    (hk : p^2 = (r-rp)*(r-rm)/(r^2+a^2))
    (hi : I ≤ g^2/2*p^2) (ht : 1 ≤ n*I) (hn : 0 ≤ n) :
    2*(r^2+a^2)/(g^2*(r-rp)*(r-rm)) ≤ n := by
  have h₁ : 0 < r-rp := by linarith
  have h₂ : 0 < r-rm := by linarith
  have h₃ : 0 < r^2+a^2 := add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (hrp.trans hr)) (sq_nonneg a)
  rw [hk, ← mul_div_assoc, le_div_iff₀ h₃] at hi
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hi hn,
    mul_le_mul_of_nonneg_right ht h₃.le]

theorem comparison_budget_kerr {p r a rp rm g b P : ℝ}
    (hk : p^2 = (r-rp)*(r-rm)/(r^2+a^2))
    (ht : 32*b/(9*g^4*p^4) ≤ P) :
    32*b*(r^2+a^2)^2/(9*g^4*(r-rp)^2*(r-rm)^2) ≤ P := by
  rw [show p^4=(p^2)^2 by ring, hk, div_pow, mul_pow, ← mul_div_assoc, div_div_eq_mul_div] at ht
  simpa only [mul_assoc] using ht

theorem extremal_factor {r M a p : ℝ} (ha : a^2=M^2)
    (hk : p^2 = (r^2-2*M*r+a^2)/(r^2+a^2)) :
    p^4 = (r-M)^4/(r^2+M^2)^2 := by
  rw [show p^4=(p^2)^2 by ring, hk, ha, div_pow]
  ring

/-- For 2k sites, order first all the upward flips and then the
downward flips. Permutations within each class have multiplicity k!. -/
theorem count_cap (m k : ℕ) :
    m.descFactorial (2*k) ≤ (m*(m-1))^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show 2*k+2=(2*k+1)+1 by omega,
      Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
    calc
      _ ≤ (m-1)*(m*((m*(m-1))^k)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) ih)
      _ = _ := by ring

theorem term_cap (m k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (m.descFactorial (2*k) : ℝ) * y^k / (k.factorial : ℝ)^2 ≤
    (((m*(m-1) : ℕ) : ℝ)*y)^k / (k.factorial : ℝ) := by
  have h : (m.descFactorial (2*k) : ℝ) ≤ (((m*(m-1) : ℕ) : ℝ))^k := by
    exact_mod_cast count_cap m k
  have hf : (1:ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [mul_pow]
  have hf' : (0:ℝ) < (k.factorial : ℝ) := by linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hf') hf']
  exact mul_le_mul (mul_le_mul_of_nonneg_right h (pow_nonneg hy k))
    (by nlinarith) hf'.le (by positivity)

theorem chi_bound (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (∑ k ∈ range (m/2+1), (m.descFactorial (2*k) : ℝ) * y^k / (k.factorial : ℝ)^2)
      ≤ exp (((m*(m-1) : ℕ) : ℝ)*y) := by
  exact (sum_le_sum (fun k _ => term_cap m k hy)).trans
    (sum_le_exp_of_nonneg (by positivity) _)

end
end ClockRelay
#print axioms ClockRelay.reduce_ratio
#print axioms ClockRelay.reference_pos
#print axioms ClockRelay.resonant
#print axioms ClockRelay.upper_ratio
#print axioms ClockRelay.lower_ratio
#print axioms ClockRelay.detuned
#print axioms ClockRelay.gibbs_cap
#print axioms ClockRelay.wiring_band
#print axioms ClockRelay.small_lapse
#print axioms ClockRelay.small_exp
#print axioms ClockRelay.opposite_preferences
#print axioms ClockRelay.two_hops
#print axioms ClockRelay.star_polynomial
#print axioms ClockRelay.quadratic_band
#print axioms ClockRelay.parallel_budget
#print axioms ClockRelay.required_links
#print axioms ClockRelay.enough_links
#print axioms ClockRelay.phase_balance
#print axioms ClockRelay.overlap_count
#print axioms ClockRelay.variance_cap
#print axioms ClockRelay.block_size
#print axioms ClockRelay.sum_caps
#print axioms ClockRelay.power_test
#print axioms ClockRelay.collective_sufficient
#print axioms ClockRelay.block_necessary
#print axioms ClockRelay.collective_necessary
#print axioms ClockRelay.axis_factor
#print axioms ClockRelay.link_budget_kerr
#print axioms ClockRelay.comparison_budget_kerr
#print axioms ClockRelay.extremal_factor
#print axioms ClockRelay.count_cap
#print axioms ClockRelay.term_cap
#print axioms ClockRelay.chi_bound
