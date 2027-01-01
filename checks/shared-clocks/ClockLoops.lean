import Mathlib

/-! Cycle observables and thermal sign selection. See CLOCK_LOOPS.md. -/
namespace ClockLoops
noncomputable section
open Finset Real

/-- Return of both relay and slow-port occupations. -/
theorem port_balance (fast slow turns : ℕ)
    (hrelay : (fast+slow)%2 = 0) (hport : (slow+turns)%2 = 0) :
    fast%2 = slow%2 ∧ fast%2 = turns%2 ∧ fast%2 ≤ slow ∧ fast%2 ≤ turns := by
  omega

theorem vertex_even {ι : Type*} (s : Finset ι) (fast touches : ι → ℕ) (k : ℕ)
    (he : ∀ i ∈ s, fast i%2 = touches i%2)
    (ht : ∑ i ∈ s, touches i = 2*k) :
    (∑ i ∈ s, fast i%2)%2 = 0 := by
  rw [sum_congr rfl he, ← Finset.sum_nat_mod, ht]
  omega

/-- Count all redshifted relay hops and slow-station hops. -/
theorem weak_hops {ι : Type*} (s : Finset ι) (fast slow touches : ι → ℕ) (k : ℕ)
    (he : ∀ i ∈ s, (fast i+slow i)%2=0 ∧ (slow i+touches i)%2=0)
    (ht : ∑ i ∈ s, touches i = 2*k) :
    3*(∑ i ∈ s, fast i%2) ≤ 2*((∑ i ∈ s, slow i)+k) := by
  have a : (∑ i ∈ s, fast i%2) ≤ ∑ i ∈ s, slow i :=
    sum_le_sum fun i h => (port_balance _ _ _ (he i h).1 (he i h).2).2.2.1
  have b : (∑ i ∈ s, fast i%2) ≤ ∑ i ∈ s, touches i :=
    sum_le_sum fun i h => (port_balance _ _ _ (he i h).1 (he i h).2).2.2.2
  omega

theorem square_parity (a b c d : ℕ)
    (ha : (a+b)%2=0) (hb : (b+c)%2=0) (hc : (c+d)%2=0) :
    a%2=b%2 ∧ b%2=c%2 ∧ c%2=d%2 := by omega

theorem square_cost (m : ℕ) (h : 3*4 ≤ 2*m) : 6 ≤ m := by omega

def mass (a b c d r : ℝ) := (1+r*a*b*c*d)/16

theorem triple_uniform (a b c r : ℝ) : mass a b c 1 r + mass a b c (-1) r = 1/8 := by
  unfold mass; ring

theorem flux_probability (r : ℝ) :
    8 * mass 1 1 1 1 r = (1+r)/2 ∧ 8 * mass 1 1 1 (-1) r = (1-r)/2 := by
  unfold mass; constructor <;> ring

theorem hopping_power (p : ℝ) (k m : ℕ) (hp : 0 < p) (hu : p ≤ 1) (h : k ≤ m) :
    0 < p^m ∧ p^m ≤ p^k :=
  ⟨by positivity, pow_le_pow_of_le_one hp.le hu h⟩

theorem path_cap {p B n : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ B) (hn : 0 ≤ n) (k : ℕ) (a : ℕ → ℝ)
    (ha : Summable a)
    (h : ∀ l, a l ≤ p^k*n*(B^l/(l.factorial:ℝ))) :
    ∑' l, a l ≤ p^k*n*exp B := by
  apply le_of_tendsto ha.hasSum.tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro m
  apply (sum_le_sum (s := range m) (fun i _ => h i)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hb m) (by positivity)

theorem normalized_signal {Z W U L N p : ℝ} {k : ℕ} (hp : 0 ≤ p)
    (hl : 0 < L) (hu : 0 < U) (hZ : 1 ≤ Z) (hZ' : Z ≤ U)
    (hW : L*p^k ≤ W) (hW' : W ≤ N*p^k) :
    L/U*p^k ≤ W/Z ∧ W/Z ≤ N*p^k := by
  have hpos := mul_nonneg hl.le (pow_nonneg hp k)
  have hz : 0 < Z := by linarith
  constructor
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ hu hz]
    exact (mul_le_mul_of_nonneg_left hZ' hpos).trans (mul_le_mul_of_nonneg_right hW hu.le)
  · rw [div_le_iff₀ hz]
    exact hW'.trans (le_mul_of_one_le_right (hpos.trans (hW.trans hW')) hZ)

theorem square_clock (a b c d : ℝ) :
    (a-c)-(a-d)+(b-d)-(b-c) = 0 := by ring

theorem bare_four_signal (a b c d p : ℝ) :
    (a*p)*(b*p)*(c*p)*(d*p) = (a*b*c*d)*p^4 := by ring

/-- y bounds |z|^2/sqrt(u v) locally. Directed circuits of length
2k contribute at most M y² times r^(k-1), for r chosen from either
the Frobenius or the degree bound. -/
theorem circuit_series {x r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (a : ℕ → ℝ) (ha : Summable a) (h : ∀ j, a j ≤ x*r*r^j) :
    ∑' j, a j ≤ x*r/(1-r) := by
  have hs := (hasSum_geometric_of_lt_one hr hr').mul_left (x*r)
  rw [div_eq_mul_inv]
  exact (ha.tsum_le_tsum h hs.summable).trans_eq hs.tsum_eq

/-- If the circuit sum is at most 1/4 then the trace norm is
too small for equal-prior error at most 1/3. -/
theorem detection_floor {d s : ℝ} (h : 2/3 ≤ d)
    (hu : d^2 ≤ exp s - 1) : 1/4 < s := by
  by_contra! h'
  have hh : exp s * exp (-s) = 1 := by rw [← exp_add]; simp
  have hm : 3/4 ≤ exp (-s) := by linarith [add_one_le_exp (-s)]
  have hv : exp s ≤ 4/3 := by
    linarith only [hh,mul_le_mul_of_nonneg_left hm (exp_pos s).le]
  nlinarith

theorem needed_edges {M y : ℝ} (hm : 0 ≤ M)
    (h : M*y^2 < 1 → 1/4 < (M*y^2)^2/(1-M*y^2)) :
    1/4 ≤ M*y^2 := by
  by_contra! hh
  have u := h (by linarith)
  rw [lt_div_iff₀ (by linarith)] at u
  have hx := mul_nonneg hm (sq_nonneg y)
  nlinarith

theorem degree_cost {M y d : ℝ} (hu : 1/4 ≤ M*y^2)
    (h : (d*y)^2 < 1 → 1/4 < M*y^2*(d*y)^2/(1-(d*y)^2)) :
    1/8 ≤ M*d^2*y^4 := by
  rcases lt_or_ge ((d*y)^2) (1/2) with l|l
  · have u := h (by linarith)
    rw [lt_div_iff₀ (by linarith)] at u
    linarith
  · linarith only [mul_le_mul hu l (by norm_num) (by linarith)]

theorem rectangle_count {n : ℝ} (hn : 2 ≤ n) :
    n^4/16 ≤ (n*(n-1)/2)^2 := by
  have h : n^2/4 ≤ n*(n-1)/2 := by nlinarith
  linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ n^2/4) h 2]

theorem overlap_cap {n q : ℝ} (hn : 2 ≤ n) (hq : 0 ≤ q) (h₁ : q ≤ 1)
    (h₂ : n*q^2 ≤ 2) :
    1+4*(n-2)^2*q^6+4*(n-2)*q^4 ≤ 25 := by
  have hk : 0 ≤ (n-2)*q^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hh : (n-2)*q^2 ≤ 2 := by nlinarith
  have ha : q^2 ≤ 1 := by simpa using pow_le_pow_left₀ hq h₁ 2
  have hw : ((n-2)*q^2)^2 ≤ 2^2 := pow_le_pow_left₀ hk hh 2
  linarith only [mul_le_mul hw ha (sq_nonneg _) (by norm_num),
    mul_le_mul hh ha (sq_nonneg _) (by norm_num)]

theorem score_test {L z V : ℝ} (h : 400 ≤ L*z^8)
    (hv : V ≤ 25*L) (hl : 0 < L) (hz : 0 < z) :
    V/(L*z^4/2)^2 ≤ 1/4 := by
  rw [div_le_iff₀ (by positivity)]
  linarith only [hv,mul_le_mul_of_nonneg_left h hl.le]

theorem enough_rectangles {L z n b : ℝ} (hb : 0 ≤ b)
    (h : 6400 ≤ b*n^4*z^8) (hl : b*(n*(n-1)/2)^2 ≤ L) (hn : 2 ≤ n) :
    400 ≤ L*z^8 := by
  have hm := (mul_le_mul_of_nonneg_left (rectangle_count hn) hb).trans hl
  linarith only [h, mul_le_mul_of_nonneg_right hm (show 0 ≤ z^8 by positivity)]

theorem complete_cost {b n z : ℝ} (hn : 0 < n) (hz : 0 < z)
    (hb : b ≤ 6400/(n^4*z^8)+1) :
    b*n^2 ≤ 6400/(n^2*z^8)+n^2 := by
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)] at hb ⊢
  apply le_of_mul_le_mul_right _ (show 0 < n^2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg n)]

/-- Bounds certified by the external matrix interval calculation are
premises here. This only converts the joint moment to probabilities. -/
theorem parity_reading {r : ℝ} (lo : 0.99521298 < r) (hi : r < 0.995213) :
    0.99760649 < 8*mass 1 1 1 1 r ∧ 8*mass 1 1 1 1 r < 0.9976065 := by
  rw [(flux_probability r).1]
  constructor <;> linarith

/-- A parity readout has an odd number of bit flips iff the product
of error signs is negative. Independent factors multiply the moment. -/
theorem noisy_square (r e : ℝ) :
    ((1-e)-e)^4*r = r*(1-2*e)^4 := by ring

/-- Stability under a small perturbation: symmetrized relative entropy
and Pinsker supply the two scalar premises in thermal units. -/
theorem thermal_perturbation {d cost err : ℝ} (hc : 0 ≤ cost)
    (hp : d^2 ≤ cost*d) (he : |err| ≤ d) : |err| ≤ cost := by
  apply he.trans
  by_contra! h
  nlinarith

/-- If x is a non-empty balanced signed edge set on a finite graph,
a leaf cannot carry any of its nonzero entries. -/
theorem leaf_zero {ι : Type*} (s : Finset ι) (i : ι) (hi : i ∈ s) (x : ι → ℤ)
    (h : ∑ j ∈ s, x j = 0) (hz : ∀ j ∈ s, j ≠ i → x j = 0) : x i = 0 := by
  rw [sum_eq_single_of_mem i hi hz] at h
  exact h

/-- The two orientations of a local exchange cancel the anchor phase
at their common vertex. This holds for uneven local frequencies. -/
theorem gauge_cancel (u v w x a b c d : ℝ) :
    ((u+a-c)-(v+a-d)-(w+b-c)+(x+b-d)) = u-v-w+x := by ring

/-- A single square's twisted response has neither a one- nor a
two-site gap test when the four gaps are distinct. -/
theorem unequal_gaps {p : ℝ} (hp : 0 < p) (hu : p ≤ 1/4) :
    0 < 3/4-p ∧ 3/4-p < 3/4-p/2 ∧ 3/4-p/2 < 1-p ∧ 1-p < 1-p/2 ∧
    (1-p)+(3/4-p/2) = (1-p/2)+(3/4-p) := by
  constructor
  · linarith
  refine ⟨by linarith,by linarith,by linarith,by ring⟩

/-- In the double cover of the twelve-site matter ring the opposite
sheet is reached by adding twelve. A nearest-neighbour tour takes at
least twelve hops. -/
theorem double_cover (steps forward back : ℕ)
    (h : steps = forward+back)
    (hflip : ((forward : ℤ)-(back : ℤ)) % 24 = 12) : 12 ≤ steps := by omega

theorem first_tours (forward back : ℕ)
    (h : forward+back = 12)
    (hflip : ((forward : ℤ)-(back : ℤ)) % 24 = 12) :
    (forward = 12 ∧ back = 0) ∨ (forward = 0 ∧ back = 12) := by omega

/-- The positive full-tour product for lapses 1,p,3/4,p/2.
Each station supplies two port couplings and a local exchange. -/
theorem tour_coefficient (p : ℝ) :
    (1*p*(3/4)*(p/2))^3 = 27/512*p^6 := by ring

/-- Monotonicity used for enclosure squaring. -/
theorem product_enclosure {ι : Type*} (s : Finset ι)
    (x y l r u v : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ l i ∧ l i ≤ x i ∧ x i ≤ u i)
    (k : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ y i ∧ y i ≤ v i) :
    (∑ i ∈ s, l i*r i) ≤ ∑ i ∈ s, x i*y i ∧
    (∑ i ∈ s, x i*y i) ≤ ∑ i ∈ s, u i*v i := by
  constructor
  · exact sum_le_sum fun i hi =>
      mul_le_mul (h i hi).2.1 (k i hi).2.1 (k i hi).1 ((h i hi).1.trans (h i hi).2.1)
  · exact sum_le_sum fun i hi =>
      mul_le_mul (h i hi).2.2 (k i hi).2.2 ((k i hi).1.trans (k i hi).2.1)
        ((h i hi).1.trans ((h i hi).2.1.trans (h i hi).2.2))

end
end ClockLoops
#print axioms ClockLoops.port_balance
#print axioms ClockLoops.vertex_even
#print axioms ClockLoops.weak_hops
#print axioms ClockLoops.square_parity
#print axioms ClockLoops.square_cost
#print axioms ClockLoops.triple_uniform
#print axioms ClockLoops.flux_probability
#print axioms ClockLoops.hopping_power
#print axioms ClockLoops.path_cap
#print axioms ClockLoops.normalized_signal
#print axioms ClockLoops.square_clock
#print axioms ClockLoops.bare_four_signal
#print axioms ClockLoops.circuit_series
#print axioms ClockLoops.detection_floor
#print axioms ClockLoops.needed_edges
#print axioms ClockLoops.degree_cost
#print axioms ClockLoops.rectangle_count
#print axioms ClockLoops.overlap_cap
#print axioms ClockLoops.score_test
#print axioms ClockLoops.enough_rectangles
#print axioms ClockLoops.complete_cost
#print axioms ClockLoops.parity_reading
#print axioms ClockLoops.noisy_square
#print axioms ClockLoops.thermal_perturbation
#print axioms ClockLoops.leaf_zero
#print axioms ClockLoops.gauge_cancel
#print axioms ClockLoops.unequal_gaps
#print axioms ClockLoops.double_cover
#print axioms ClockLoops.first_tours
#print axioms ClockLoops.tour_coefficient
#print axioms ClockLoops.product_enclosure
