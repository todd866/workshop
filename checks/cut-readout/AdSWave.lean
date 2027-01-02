import Mathlib

noncomputable section
namespace AdSWave

/-- Normalized coefficients P = r p, A = -(1-r²)T, B = r²(1-r²)Q,
H = r²(1-r²) times the mixed coefficient before its factor of two. -/
structure Law where
  P : ℝ
  A : ℝ
  B : ℝ
  H : ℝ

def ads : Law := ⟨1,1,1,0⟩

def residual (s : ℝ) (l : Law) (k : ℝ) :=
  (1-s)*k*(k-1) - 4*s*k - 2*s + l.P*((1-s)*k-2*s) +
    l.A*s*(k+2)^2 + 2*l.H*k*(k+2) - l.B*k^2

def reverse (l : Law) : Law := {l with H := -l.H}

theorem allModes (s k : ℝ) : residual s ads k = 0 := by
  unfold residual ads
  ring

theorem split (s k : ℝ) (l : Law) :
    residual s l k - residual s (reverse l) k = 4*l.H*k*(k+2) := by
  unfold residual reverse
  ring

theorem recoverP (s : ℝ) (l : Law) :
    (1+s)*(l.P-1) = 2*residual s l 1 - residual s l 2/2 -
      5*residual s l 0/2 - 4*l.H := by
  unfold residual
  ring

theorem recoverA (s : ℝ) (l : Law) :
    4*s*(l.A-1) = residual s l 0 + 2*s*(l.P-1) := by
  unfold residual
  ring

theorem recoverB (s : ℝ) (l : Law) :
    l.B-1 = s*(l.A-1) + 2*l.H -
      (residual s l 2 - 2*residual s l 1 + residual s l 0)/2 := by
  unfold residual
  ring

theorem unique (s : ℝ) (hs : 0 < s) (l : Law)
    (h0 : residual s l 0 = 0) (h1 : residual s l 1 = 0)
    (h2 : residual s l 2 = 0) (hm : residual s (reverse l) 1 = 0) :
    l = ads := by
  have h : l.H = 0 := by linarith only [split s 1 l, h1, hm]
  have p : l.P - 1 = 0 := by
    apply (mul_eq_zero.mp (show (1+s)*(l.P-1) = 0 by
      linarith only [recoverP s l,h,h0,h1,h2])).resolve_left (by positivity)
  have a : l.A - 1 = 0 := by
    apply (mul_eq_zero.mp (show 4*s*(l.A-1) = 0 by rw [recoverA,h0,p]; ring)).resolve_left
      (by positivity)
  have b : l.B - 1 = 0 := by rw [recoverB,a,h,h0,h1,h2]; ring
  cases l
  simp only [Law.mk.injEq, ads] at *
  exact ⟨by linarith,by linarith,by linarith,h⟩

def rival (s q : ℝ) : Law :=
  ⟨1+2*q, 1+q, 1+s*q-(1+s)*q, -(1+s)*q/2⟩

theorem oneDirection (s q k : ℝ) : residual s (rival s q) k = 0 := by
  unfold residual rival
  ring

theorem opposite (s q : ℝ) :
    residual s (reverse (rival s q)) 1 = 6*(1+s)*q := by
  unfold residual reverse rival
  ring

def profile (n : ℕ) (r : ℝ) := (1-r^2)*r^n
def slope (n : ℕ) (r : ℝ) := -2*r*r^n + (1-r^2)*n*r^(n-1)
def second (n : ℕ) (r : ℝ) := -2*r^n - 4*r*n*r^(n-1) +
  (1-r^2)*n*((n:ℝ)-1)*r^(n-2)

theorem derivative (n : ℕ) (r : ℝ) :
    HasDerivAt (profile n) (slope n r) r := by
  convert (((hasDerivAt_id' r).pow 2).const_sub 1).mul ((hasDerivAt_id' r).pow n) using 1
  · rfl
  · simp [slope]; ring

theorem derivative2 (n : ℕ) (r : ℝ) :
    HasDerivAt (slope n) (second n r) r := by
  unfold slope
  convert (((hasDerivAt_id' r).const_mul (-2)).mul ((hasDerivAt_id' r).pow n)).add
    (((((hasDerivAt_id' r).pow 2).const_sub 1).mul_const (n:ℝ)).mul
      ((hasDerivAt_id' r).pow (n-1))) using 1
  cases n with
  | zero => simp [second]
  | succ m => simp [second, Nat.succ_sub_succ_eq_sub]; ring

theorem wave (n : ℕ) (r : ℝ) (l : Law) :
    r^2*second n r + r*l.P*slope n r +
      (l.A*r^2*((n:ℝ)+2)^2 + 2*l.H*n*((n:ℝ)+2) - l.B*n^2)*r^n =
    r^n * residual (r^2) l n := by
  unfold second slope residual
  match n with
  | 0 => norm_num; ring
  | 1 => norm_num; ring
  | m+2 => simp [pow_succ]; ring

theorem determinant (s q : ℝ) :
    (rival s q).A * (rival s q).B * s + (rival s q).H^2 =
      s + (1-s)^2*q^2/4 := by
  unfold rival
  ring

theorem diskChange (x : ℝ) :
    1-(2*x/(1+x^2))^2 = (1-x^2)^2/(1+x^2)^2 := by
  field_simp
  ring

theorem radialMetric (x : ℝ) (hx : x^2 < 1) :
    (2*(1-x^2)/(1+x^2)^2)^2 / (1-(2*x/(1+x^2))^2)^2 =
    4/(1-x^2)^2 := by
  have h : 0 < 1-x^2 := by linarith
  rw [diskChange]
  field_simp
  ring

theorem angularMetric (x : ℝ) (hx : x^2 < 1) :
    (2*x/(1+x^2))^2 / (1-(2*x/(1+x^2))^2) = 4*x^2/(1-x^2)^2 := by
  have h : 0 < 1-x^2 := by linarith
  rw [diskChange]
  field_simp
  ring

theorem cylinder {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => ((n:ℂ)+1)*z^n) (1/(1-z)^2) := by
  simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 hz

theorem traceLimit (n : ℕ) :
    Filter.Tendsto (fun r : ℝ => profile n r / (1-r^2))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have h : Filter.Tendsto (fun r : ℝ => r^n)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    simpa using ((show Continuous (fun r : ℝ => r^n) by fun_prop).continuousWithinAt
      (x := (1:ℝ)) (s := Set.Iio 1)).tendsto
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hl
  change r < 1 at hr
  change 0 < r at hl
  have hp : 0 < 1-r^2 := by nlinarith
  rw [profile, mul_div_cancel_left₀ _ hp.ne']

theorem radialFlux {J : ℝ → ℝ}
    (h : ∀ r ∈ Set.Ioo (0:ℝ) 1, HasDerivAt J (J r/r) r)
    {x y : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    J x / x = J y / y := by
  have hd : ∀ r ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (fun t => J t/t) 0 r := by
    intro r hr
    have e := (h r hr).div (hasDerivAt_id' r) hr.1.ne'
    simp only [div_mul_cancel₀ _ hr.1.ne', mul_one, sub_self, zero_div] at e
    exact e
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0:ℝ) 1).isPreconnected
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hx hy

theorem transfer (r : ℝ) (z : ℂ) (h : ‖(r:ℂ)*z‖ < 1) :
    HasSum (fun n : ℕ => ((n:ℂ)+1)*z^n*(profile n r : ℂ))
      ((1-(r:ℂ)^2)/(1-(r:ℂ)*z)^2) := by
  have hs := (cylinder h).mul_left (1-(r:ℂ)^2)
  rw [mul_one_div] at hs
  refine hs.congr_fun ?_
  intro n
  simp only [profile, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, mul_pow]
  ring

theorem signForced (s : ℝ) (hs : 0 < s) (hu : s < 1) (l : Law)
    (h0 : residual s l 0 = 0) (h1 : residual s l 1 = 0)
    (h2 : residual s l 2 = 0) (hm : residual s (reverse l) 1 = 0) :
    -l.A/(1-s) < 0 ∧ 0 < l.B/(s*(1-s)) ∧ l.H = 0 := by
  rw [unique s hs l h0 h1 h2 hm]
  have hp : 0 < 1-s := by linarith
  exact ⟨div_neg_of_neg_of_pos (by norm_num [ads]) hp,
    div_pos one_pos (mul_pos hs hp), rfl⟩

end AdSWave
