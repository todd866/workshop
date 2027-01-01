import Mathlib

/- Local clock algebra, scalar population bounds and discrete iteration for
   CLOCK_RAY_TREE.md. The torus averaging and the physical inputs are external. -/
namespace RayTree

theorem clocks (a b : ℝ) :
    let k := (a-b)/40
    a-20*k = (a+b)/2 ∧ b+20*k = (a+b)/2 := by
  dsimp
  constructor <;> ring

theorem commonTurn {w : ℝ} (hw : 0 < w) (x y : ℝ) :
    0 < 2*Real.pi/w ∧
    (x+w*(2*Real.pi/w),y+w*(2*Real.pi/w)) = (x+2*Real.pi,y+2*Real.pi) := by
  have h : w*(2*Real.pi/w) = 2*Real.pi := by field_simp
  rw [h]
  exact ⟨by positivity, rfl⟩

-- A mixed block would force its coefficient to equal both signs of the mode.
theorem mixed {u k : ℤ} (h : u = k) (j : u = -k) : k = 0 := by omega

theorem reversibleAdd (a b : ℝ) : (a+b-b,b) = (a,b) := by simp

theorem noise {x : ℝ} (h : 199/200 ≤ x) :
    1/2 ≤ x^76 := by
  have l : (1/2:ℝ) ≤ (199/200:ℝ)^76 := by norm_num
  exact l.trans (pow_le_pow_left₀ (by norm_num) h _)

theorem fourier {a b u v : ℝ} (ha : 2/9 ≤ a ∧ a ≤ 4/9)
    (hb : 0 ≤ b ∧ b ≤ 1/36) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    1/18 ≤ 1+2*a*u+2*b*v ∧ 1+2*a*u+2*b*v ≤ 35/18 := by
  obtain ⟨l,r⟩ := abs_le.mp hu
  obtain ⟨s,t⟩ := abs_le.mp hv
  constructor <;> nlinarith

theorem slope {a b m t x q : ℝ} (ha : 2/9 ≤ a) (hb : 0 ≤ b ∧ b ≤ 1/36)
    (ht : |t| ≤ m) (hx : |x| ≤ 2) (hq : 1/2 ≤ q) :
    m/9 ≤ q*(2*a*m + 4*b*t*x) := by
  have hm := (abs_nonneg t).trans ht
  have he : |t*x| ≤ m*2 := by rw [abs_mul]; exact mul_le_mul ht hx (abs_nonneg _) hm
  have l : 2*m/9 ≤ 2*a*m+4*b*t*x := by
    nlinarith [mul_le_mul_of_nonneg_right ha hm,
      mul_le_mul_of_nonneg_left (abs_le.mp he).1 hb.1, mul_le_mul_of_nonneg_right hb.2 hm]
  nlinarith [mul_le_mul_of_nonneg_left l (show 0 ≤ q by linarith)]

theorem nextMoment {m c f r : ℝ} (hm : 0 ≤ m) (hr : 255/256 ≤ r)
    (hf : 0 < f ∧ f ≤ 2) (hc : (m/9)*((1-m)^2/2) ≤ c) :
    255/256*(m*(1+(1-m)^2/36)) ≤ r*(m+c/f) := by
  have h : m*(1+(1-m)^2/36) ≤ m+c/f := by
    rw [add_comm m, ← sub_le_iff_le_add, le_div_iff₀ hf.1]
    nlinarith [mul_le_mul_of_nonneg_left hf.2 (show 0 ≤ m*(1-m)^2 by positivity)]
  exact mul_le_mul hr h (by positivity) (by linarith)

theorem below {m : ℝ} (hm : 0 ≤ m) (hu : m ≤ 1/2) :
    (1+1/400)*m ≤ 255/256*(m*(1+(1-m)^2/36)) := by
  have l : 1/4 ≤ (1-m)^2 := by nlinarith [sq_nonneg (m-1/2)]
  nlinarith [mul_le_mul_of_nonneg_left l hm]

theorem above {m : ℝ} (hm : 1/2 ≤ m) :
    1/2 ≤ 255/256*(m*(1+(1-m)^2/36)) := by
  have h : 0 ≤ m-1/2 := by linarith
  nlinarith [mul_nonneg h (sq_nonneg (1-m)),sq_nonneg (m-1/2)]

theorem persists (m : ℕ → ℝ) (hp : 0 < m 0) (hn : ∀ i, 0 ≤ m i)
    (step : ∀ i, 255/256*(m i*(1+(1-m i)^2/36)) ≤ m (i+1)) :
    ∃ k, ∀ i ≥ k, 1/2 ≤ m i := by
  have reaches : ∃ k, 1/2 ≤ m k := by
    by_contra! h
    have bound (i : ℕ) : (1+1/400:ℝ)^i*m 0 ≤ m i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans
          ((below (hn i) (h i).le).trans (step i))
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((1/2)/m 0) (show (1:ℝ) < 1+1/400 by norm_num)
    exact (h k).not_ge (((div_lt_iff₀ hp).mp hk).le.trans (bound k))
  obtain ⟨k,hk⟩ := reaches
  refine ⟨k, ?_⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact hk
  | succ i _ ih => exact (above ih).trans (step i)

noncomputable def pay (q gain : ℝ) := (9/64)*(1+q*gain)-38/10000

theorem matched {a b t m : ℝ} (ha : 2/9 ≤ a) (hb : 0 ≤ b) (hm : 1/2 ≤ m) :
    1/9 ≤ 2*a*m^2+2*b*t^2 := by
  have h : 1/4 ≤ m^2 := by nlinarith [sq_nonneg (m-1/2)]
  nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg m),mul_nonneg hb (sq_nonneg t)]

theorem wins {q g : ℝ} (hq : 1/2 ≤ q) (hg : 1/9 ≤ g) :
    (41/40)*(9/64) < pay q g := by
  unfold pay
  nlinarith

theorem loses {q g : ℝ} (hq : 0 ≤ q ∧ q ≤ 1/40) (hg : g ≤ 17/18) :
    pay q g < (999/1000)*(9/64) := by
  unfold pay
  nlinarith

theorem rare {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) :
    1/2 ≤ 1/2+(1-1/2)*p ∧ 1/2+(1-1/2)*p ≤ 1 := by constructor <;> linarith

theorem odds {p w v : ℝ} (hp : 0 < p ∧ p < 1) (hw : 0 < w) (hv : 0 < v) :
    let y := p*w/(p*w+(1-p)*v)
    y/(1-y) = (p/(1-p))*(w/v) := by
  have h : 0 < 1-p := by linarith
  have pos := hp.1
  have den : 0 < p*w+(1-p)*v := by positivity
  dsimp
  have hh : 1-p*w/(p*w+(1-p)*v) = (1-p)*v/(p*w+(1-p)*v) := by
    field_simp
    ring
  rw [hh]
  field_simp

theorem lead (o : ℕ → ℝ) (k : ℕ) (h : 0 < o k)
    (step : ∀ i ≥ k, (41/40)*o i ≤ o (i+1)) (target : ℝ) :
    ∃ j, ∀ i ≥ j, target < o i := by
  have bound (i : ℕ) : (41/40:ℝ)^i*o k ≤ o (k+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (step (k+i) (by omega))
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (target/o k) (show (1:ℝ) < 41/40 by norm_num)
  refine ⟨k+j, ?_⟩
  intro i hi
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
  exact ((div_lt_iff₀ h).mp hj).trans_le ((mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 41/40) (show j ≤ d by omega)) h.le).trans (bound d))

theorem flat : (32:ℝ)^2*(2/3)^40 ≤ 1/12 := by norm_num

theorem identicalCeiling : (9/64:ℝ)*(1+17/18) = 35/128 := by norm_num

theorem mixedCost : (9/64:ℝ) - 38/10000 < 9/64 := by norm_num

end RayTree
