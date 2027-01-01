import Mathlib

/- Conditional proof for CLOCK_RAY_BUFFER.md. The frequency density, angular
   averages and identification of the scalar recurrence are written arguments. -/
namespace RayBuffer
open Filter Topology

noncomputable section

def localMax : ℝ := 39/128
def serial : ℝ := 9/64
def cost : ℝ := 1/200

theorem store (x : ℝ) : x-x^2/2 = localMax + (5/8)*(x-3/8) - (x-3/8)^2/2 := by
  unfold localMax
  ring

theorem repeated :
    localMax - (3/8-(35/128)/2) = 17/256 := by unfold localMax; norm_num

theorem density {x y d : ℝ} (hx : 1/2 ≤ x ∧ x ≤ 5/2)
    (hy : 0 ≤ y ∧ y ≤ 5/2) (hd : |d| ≤ 1/40) :
    1/3 ≤ ((39/40)*x-d*y)/x^2 := by
  have h : 0 < x := by linarith
  rw [le_div_iff₀ (by positivity)]
  have a := mul_le_mul_of_nonneg_right (abs_le.mp hd).2 hy.1
  have b := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  nlinarith

theorem finiteLoss {u v : ℝ} (hu : u ≤ 15/2048) (hv : v ≤ 15/2048) :
    (u/8+v/128)/2 < 1/2048 := by linarith

theorem charge : 38/10000 + 1/1000 + 1/5000 = cost := by unfold cost; norm_num

theorem seed {r l q a f : ℝ} (hr : 1-1/65536 ≤ r) (hl : 1/4 ≤ l)
    (hq : 0 < q) (ha : 2/9 ≤ a) (hf : 0 < f) :
    0 < r*(l*serial*q*a/f) := by
  have : 0 < r := by linarith
  have : 0 < l := by linarith
  have : 0 < a := by linarith
  unfold serial
  positivity

theorem slope {a b t x m : ℝ} (ha : 2/9 ≤ a) (hb : 0 ≤ b ∧ b ≤ 1/36)
    (ht : |t| ≤ m) (hx : |x| ≤ 2) :
    2*m/9 ≤ 2*a*m+4*b*t*x := by
  have hm := (abs_nonneg t).trans ht
  have he : |t*x| ≤ m*2 := by rw [abs_mul]; exact mul_le_mul ht hx (abs_nonneg _) hm
  nlinarith [mul_le_mul_of_nonneg_right ha hm,
    mul_le_mul_of_nonneg_left (abs_le.mp he).1 hb.1, mul_le_mul_of_nonneg_right hb.2 hm]

theorem weighted {m l q k extra : ℝ} (hm : 0 ≤ m) (hl : 1/4 ≤ l) (hq : 1/2 ≤ q)
    (hk : 2*m/9 ≤ k) (he : 0 ≤ extra) :
    m/256 ≤ l*serial*(q*k+extra) := by
  have h : m/9 ≤ q*k+extra := by nlinarith
  unfold serial
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ l by linarith)]

def lower (m : ℝ) := (1-1/65536)*(m*(1+3*(1-m)^2/512))

theorem step {m c f r : ℝ} (hm : 0 ≤ m) (hr : 1-1/65536 ≤ r)
    (hf : 0 < f ∧ f ≤ 1/3) (hc : (m/256)*((1-m)^2/2) ≤ c) :
    lower m ≤ r*(m+c/f) := by
  unfold lower
  have j : m*(1+3*(1-m)^2/512) ≤ m+c/f := by
    rw [add_comm m, ← sub_le_iff_le_add, le_div_iff₀ hf.1]
    nlinarith [mul_le_mul_of_nonneg_left hf.2 (show 0 ≤ m*(1-m)^2 by positivity)]
  exact mul_le_mul hr j (by positivity) (by linarith)

theorem below {m : ℝ} (hm : 0 ≤ m) (hu : m ≤ 9/10) :
    (1+1/25000)*m ≤ lower m := by
  have l : 1/100 ≤ (1-m)^2 := by nlinarith [sq_nonneg (m-9/10)]
  unfold lower
  nlinarith [mul_le_mul_of_nonneg_left l hm]

theorem above {m : ℝ} (hm : 9/10 ≤ m) : 9/10 ≤ lower m := by
  have h : 0 ≤ m-9/10 := by linarith
  unfold lower
  nlinarith [mul_nonneg h (sq_nonneg (1-m)),sq_nonneg (m-9/10)]

theorem reaches (m : ℕ → ℝ) (hp : 0 < m 0) (hn : ∀ i, 0 ≤ m i)
    (hs : ∀ i, lower (m i) ≤ m (i+1)) :
    ∃ k, ∀ i ≥ k, 9/10 ≤ m i := by
  have once : ∃ k, 9/10 ≤ m k := by
    by_contra! h
    have bound (i : ℕ) : (1+1/25000:ℝ)^i*m 0 ≤ m i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans
          ((below (hn i) (h i).le).trans (hs i))
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((9/10)/m 0) (show (1:ℝ) < 1+1/25000 by norm_num)
    exact (h k).not_ge (((div_lt_iff₀ hp).mp hk).le.trans (bound k))
  obtain ⟨k,hk⟩ := once
  refine ⟨k, ?_⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact hk
  | succ i _ ih => exact (above ih).trans (hs i)

def solo (l : ℝ) := (1-l)*localMax + l*serial
def locked (l : ℝ) := (1-l)*(localMax-17/256)+l*(35/128)
def tree (l : ℝ) := (1-l)*(localMax-1/2048)+l*serial*(1+9/50)-cost

theorem premium {a b t m q : ℝ} (ha : 2/9 ≤ a) (hb : 0 ≤ b) (hm : 9/10 ≤ m)
    (hq : 1/2 ≤ q) : 9/50 ≤ q*(2*a*m^2+2*b*t^2) := by
  have h : 81/100 ≤ m^2 := by nlinarith [sq_nonneg (m-9/10)]
  have j : 9/25 ≤ 2*a*m^2+2*b*t^2 := by
    nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg m),mul_nonneg hb (sq_nonneg t)]
  nlinarith

theorem margins {l : ℝ} (hl : 1/4 ≤ l ∧ l ≤ 3/10) :
    solo l + 1/1300 < tree l ∧ locked l + 1/1300 < tree l := by
  unfold tree solo locked localMax serial cost
  constructor <;> linarith

theorem contracts {l a b c : ℝ} (hl : 1/4 ≤ l ∧ l ≤ 3/10) (ha : a ≤ solo l)
    (hb : b ≤ locked l) (hc : tree l ≤ c) (hu : c ≤ 1/3) :
    a ≤ (499/500)*c ∧ b ≤ (499/500)*c := by
  constructor <;> linarith [(margins hl).1,(margins hl).2]

-- The ratio of the sum of both rival populations to the tree population.
theorem invades (m o : ℕ → ℝ) (hp : 0 < m 0) (hn : ∀ i, 0 ≤ m i)
    (hs : ∀ i, lower (m i) ≤ m (i+1)) (ho : ∀ i, 0 ≤ o i)
    (hd : ∀ i, 9/10 ≤ m i → o (i+1) ≤ (499/500)*o i) :
    Tendsto (fun i => 1/(1+o i)) atTop (nhds 1) := by
  obtain ⟨k,hk⟩ := reaches m hp hn hs
  have bound (i : ℕ) : o (i+k) ≤ (499/500:ℝ)^i*o k := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add, pow_succ', mul_assoc]
      exact (hd (i+k) (hk _ (by omega))).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have limit := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 499/500) (by norm_num : (499/500:ℝ) < 1)).mul_const (o k)
  rw [zero_mul] at limit
  have hv : Tendsto o atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat k).mp (squeeze_zero (fun i => ho (i+k)) bound limit)
  have top : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (nhds 1) := tendsto_const_nhds
  simpa only [add_zero, div_one, Pi.div_def] using top.div (hv.const_add 1) (by norm_num : (1:ℝ)+0 ≠ 0)

theorem threeTypes (m x y a b c : ℕ → ℝ) (l : ℝ) (hl : 1/4 ≤ l ∧ l ≤ 3/10)
    (hp : 0 < m 0) (hn : ∀ i, 0 ≤ m i) (hs : ∀ i, lower (m i) ≤ m (i+1))
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (ha : ∀ i, a i ≤ solo l) (hb : ∀ i, b i ≤ locked l)
    (hc : ∀ i, 0 < c i ∧ c i ≤ 1/3)
    (hw : ∀ i, 9/10 ≤ m i → tree l ≤ c i)
    (rx : ∀ i, x (i+1) = x i*a i/c i)
    (ry : ∀ i, y (i+1) = y i*b i/c i) :
    Tendsto (fun i => 1/(1+(x i+y i))) atTop (nhds 1) := by
  apply invades m (fun i => x i+y i) hp hn hs (fun i => add_nonneg (hx i) (hy i))
  intro i hi
  obtain ⟨h1,h2⟩ := contracts hl (ha i) (hb i) (hw i hi) (hc i).2
  rw [rx i,ry i,← add_div,div_le_iff₀ (hc i).1]
  nlinarith only [mul_le_mul_of_nonneg_left h1 (hx i),mul_le_mul_of_nonneg_left h2 (hy i)]

theorem noSeed {l : ℝ} (hl : 1/4 ≤ l ∧ l ≤ 3/10) :
    solo l - cost < (1-l)*(localMax-1/2048)+l*serial := by
  unfold solo cost
  linarith

theorem linearStore {l : ℝ} :
    (1-l)*(3/8)+l*(35/128)-cost < (1-l)*(3/8)+l*(35/128) := by
  unfold cost
  linarith

end
end RayBuffer
