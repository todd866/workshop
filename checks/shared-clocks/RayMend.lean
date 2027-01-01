import Mathlib

/-! Local mechanics, selection, and finite estimates for CLOCK_RAY_MEND.md.
The stochastic coupling and convergence of the ring are written arguments. -/
namespace RayMend
noncomputable section

def keep (x y s : ℝ) := (x+s*y)/2
def wave (x y s : ℝ) := (x-s*y)/2

theorem reverse (x y r s : ℝ) (hs : s^2=1) :
    let u := keep x y s + r
    let v := s*(keep x y s-r)
    let w := wave x y s
    keep u v s + w = x ∧ s*(keep u v s-w) = y ∧ wave u v s = r := by
  dsimp [keep, wave]
  rcases sq_eq_one_iff.mp hs with h | h <;> subst s <;> constructor
  all_goals first | ring1 | constructor <;> ring

theorem conserve (x y r s : ℝ) (hs : s^2=1) :
    (keep x y s+r)^2 + (s*(keep x y s-r))^2 + 2*(wave x y s)^2 =
      x^2+y^2+2*r^2 := by
  rw [mul_pow s, hs]
  unfold keep wave
  linear_combination y^2*hs

theorem loss (x y s : ℝ) (hs : s^2=1) :
    x^2+y^2 - ((keep x y s)^2+(s*keep x y s)^2) = 4*(wave x y s^2/2) := by
  have h := conserve x y 0 s hs
  norm_num at h
  linarith

theorem meeting (x y s g : ℝ) (hs : s^2=1) :
    g*keep x y s + g*s*(s*keep x y s) = g*x+g*s*y := by
  unfold keep
  linear_combination g*(x+s*y)/2*hs

theorem two_bridges (x y u v : ℝ) (hu : u^2=1) (hv : v^2=1) :
    ((1-wave x y u^2)*(1-wave x y v^2) +
      (1-wave x (-y) u^2)*(1-wave x (-y) v^2))/2 =
      (1-(x^2+y^2)/4)^2 + u*v*x^2*y^2/4 := by
  unfold wave
  rcases sq_eq_one_iff.mp hu with h|h <;> subst u <;>
    rcases sq_eq_one_iff.mp hv with e|e <;> subst v <;> ring

theorem four_cycle (m₂ m₄ : ℝ) (h : m₂=1/3) (g : m₄=1/5) :
    ((m₂/2 - (m₄-m₂^2)/8)/2)^2 = 49/8100 := by
  rw [h,g]; norm_num

theorem selection (a b m : ℝ) :
    (1+m)/2*(a+b) - (1-m)/2*(a-b) = a*m+b := by ring

theorem restorative (a b x y : ℝ) (h : a*y+b=y) :
    a*x+b-y = a*(x-y) := by linarith

theorem finite_cost (E p : ℕ → ℝ) (h : ∀ i, E i - E (i+1) = 4*p i) (n : ℕ) :
    4*(∑ i ∈ Finset.range n, p i) = E 0 - E n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, ← h]
    ring

theorem quiet (p : ℕ → ℝ) (h : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    1-(∑ i ∈ Finset.range n, p i) ≤ ∏ i ∈ Finset.range n, (1-p i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hp := (h n).1
    have ht := (h n).2
    have hsum : 0 ≤ ∑ i ∈ Finset.range n, p i :=
      Finset.sum_nonneg fun i _ => (h i).1
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ht), mul_nonneg hsum hp]

theorem isolated_flip (p : ℕ → ℝ) (h : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (E : ℕ → ℝ) (he : ∀ i, E i - E (i+1) = 4*p i)
    (h0 : E 0 ≤ 2) (hn : ∀ i, 0 ≤ E i) (n j : ℕ) (hj : j < n) :
    p j/2 ≤ p j * ∏ i ∈ (Finset.range n).erase j, (1-p i) := by
  have hq := quiet p h n
  have cost := finite_cost E p he n
  have hw : 1/2 ≤ ∏ i ∈ Finset.range n, (1-p i) := by linarith [hn n]
  have hne : j ∈ Finset.range n := Finset.mem_range.mpr hj
  rw [← Finset.mul_prod_erase _ (fun i => 1-p i) hne] at hw
  have hnn : 0 ≤ ∏ i ∈ (Finset.range n).erase j, (1-p i) :=
    Finset.prod_nonneg fun i _ => sub_nonneg.mpr (h i).2
  have hpos := (h j).1
  have hhalf : 1/2 ≤ ∏ i ∈ (Finset.range n).erase j, (1-p i) := by
    nlinarith [mul_nonneg hpos hnn]
  linarith [mul_le_mul_of_nonneg_left hhalf hpos]

theorem fresh (u v : ℝ) : ((u-v)^2/8 + (-u-v)^2/8)/2 ≥ u^2/8 := by
  nlinarith [sq_nonneg v]

theorem repair (n r p : ℝ) (hn : 4 ≤ n) (hr : n-2 ≤ r)
    (hp : r/(24*n) ≤ p) : 1/48 ≤ p := by
  apply le_trans _ hp
  rw [le_div_iff₀ (by linarith : 0 < 24*n)]
  linarith

theorem repair_sum (N : ℝ) (hn : 4 ≤ N) (J : Finset ℕ)
    (count rate event : ℕ → ℝ) (total : N-2 ≤ ∑ i ∈ J, count i)
    (rates : ∀ i ∈ J, count i/(12*N) ≤ rate i)
    (survives : ∀ i ∈ J, rate i/2 ≤ event i) :
    1/48 ≤ ∑ i ∈ J, event i := by
  apply repair N (∑ i ∈ J, count i) _ hn total
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  rw [show count i/(24*N) = count i/(12*N)/2 by ring]
  exact (div_le_div_of_nonneg_right (rates i hi) (by norm_num : (0:ℝ) ≤ 2)).trans
    (survives i hi)

theorem incompatible (x h : ℝ) (cycle : x = h*x) (bad : h = -1) : x = 0 := by
  rw [bad] at cycle
  linarith

theorem restored_mean (x y : ℝ) (h : x+y = 0) :
    keep x y 1 = 0 ∧ keep y x 1 = 0 := by
  unfold keep
  constructor <;> linarith

theorem polarity (x y : ℝ) :
    (wave x y 1)^2 * (wave x y 1)^2 -
      (wave x y 1)^2 * (wave x y (-1))^2 +
    (wave x (-y) 1)^2 * (wave x (-y) 1)^2 -
      (wave x (-y) 1)^2 * (wave x (-y) (-1))^2 = x^2*y^2 := by
  unfold wave
  ring

end
end RayMend
