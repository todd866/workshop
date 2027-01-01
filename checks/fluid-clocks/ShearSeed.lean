import Mathlib

/-! Finite algebra behind SHEAR_SEED.md. The population model, hitting-time
argument and calibration assumptions are specified in the accompanying note. -/
namespace ShearSeed
noncomputable section

def h (t : ℝ) := 2*t/(1+t^2)
def r (t : ℝ) := t^2/(1+t^2)
def A : ℝ := 1811/6144
def B : ℝ := 65/48
def W (b k : ℝ) : ℝ :=
  let z := (b+k)/2
  z^2*(B-z^2-A*(b^2+k^2)/2)
def V (n t : ℝ) := (n-2)/2*W (h t) (h t) - (n-1)*r t/2

theorem two_pass (a b t : ℝ) (p : b=t*a) (q : a^2+b^2=1) :
    b*a+a*b=h t := by
  subst b
  unfold h
  rw [eq_div_iff (by positivity : (1:ℝ)+t^2 ≠ 0)]
  linear_combination 2*t*q

theorem intensity (t : ℝ) : h t ^ 2 = 4*r t*(1-r t) := by
  unfold h r
  field_simp
  ring

theorem reflection (b k : ℝ) : W (-b) (-k)=W b k := by unfold W; ring
theorem cancellation (b : ℝ) : W b (-b)=0 := by simp [W]
theorem exchange (b k : ℝ) : W b k=W k b := by unfold W; ring

def slope (b k : ℝ) :=
  let z := (b+k)/2
  z*(B-2*z^2-A*(b^2+k^2)/2)-A*b*z^2

theorem cubic_bound (b z : ℝ) (hb : b ≤ 3/5) (hz : z ≤ 3/5)
    (lo : 0 ≤ z) (h2 : b ≤ 2*z) : 2*b/5 ≤ z*(113/100-2*z^2) := by
  by_cases c : z ≤ 3/10
  · have q : 0 ≤ 113/100-2*z^2-4/5 := by nlinarith
    nlinarith [mul_nonneg lo q]
  · have q := mul_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_not_ge c))
      (sub_nonneg.mpr hz)) (show 0 ≤ z+9/10 by linarith)
    linarith only [hb, hz, show 324/1000-13*z/100 ≤ z*(113/100-2*z^2) by nlinarith [q]]

theorem slope_bound (b k : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 3/5)
    (k0 : 0 ≤ k) (k1 : k ≤ 3/5) : 2*b/5 ≤ slope b k := by
  let z := (b+k)/2
  have z0 : 0 ≤ z := by dsimp [z]; linarith
  have z1 : z ≤ 3/5 := by dsimp [z]; linarith
  have q : 0 ≤ B-113/100-A*((b^2+k^2)/2+b*z) := by
    unfold A B
    nlinarith [mul_nonneg (sub_nonneg.mpr b1) (sub_nonneg.mpr z1)]
  apply le_trans (cubic_bound b z b1 z1 z0 (by dsimp [z]; linarith))
  change _ ≤ z*(B-2*z^2-A*(b^2+k^2)/2)-A*b*z^2
  nlinarith only [mul_nonneg z0 q]

theorem increment (a b k : ℝ) :
    W b k-W a k=(b-a)/6*(slope a k+4*slope ((a+b)/2) k+slope b k) := by
  unfold W slope
  ring

theorem gain (a b k : ℝ) (a0 : 0 ≤ a) (ab : a ≤ b) (b1 : b ≤ 3/5)
    (k0 : 0 ≤ k) (k1 : k ≤ 3/5) : (b^2-a^2)/5 ≤ W b k-W a k := by
  rw [increment]
  have p := slope_bound a k a0 (ab.trans b1) k0 k1
  have q := slope_bound ((a+b)/2) k (by linarith) (by linarith) k0 k1
  have s := slope_bound b k (a0.trans ab) b1 k0 k1
  have m : 6*(b+a)/5 ≤ slope a k+4*slope ((a+b)/2) k+slope b k := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left m (sub_nonneg.mpr ab)]

theorem gain_cost (x y k : ℝ) (hx : 0 ≤ h x) (hy : h y ≤ 3/5)
    (hxy : h x ≤ h y) (k0 : 0 ≤ k) (k1 : k ≤ 3/5)
    (rxy : r x ≤ r y) (ry : r y ≤ 1/10) :
    16/25*(r y-r x) ≤ W (h y) k-W (h x) k := by
  have g := gain _ _ _ hx hxy hy k0 k1
  rw [intensity, intensity] at g
  nlinarith [mul_nonneg (sub_nonneg.mpr rxy) (show 0 ≤ 1/5-r x-r y by linarith)]

theorem private_cost (n u v : ℝ) (hn : 12 ≤ n) (hu : 0 < u)
    (hv : 16/25*u ≤ v) : 0 < (n-2)*v-(n-1)*u/2 := by
  nlinarith [mul_nonneg (show 0 ≤ n-2 by linarith) (sub_nonneg.mpr hv),
    mul_nonneg (sub_nonneg.mpr hn) hu.le]

def delta (n i X Y Z c : ℝ) :=
  ((i-1)*Y+(n-2*i)*Z-(n-i-1)*X)/(n-1)-c

theorem pair_sum (n i X Y Z c : ℝ) (hn : 1 < n) :
    delta n i X Y Z c + delta n (n-i) X Y Z c =
    (n-2)*(Y-X)/(n-1)-2*c := by
  unfold delta
  field_simp
  ring

theorem total (m : ℕ) (x y : ℝ) (hm : 1 ≤ m) :
    let n : ℝ := (m:ℝ)+1
    let f := fun j : ℕ => delta n ((j:ℝ)+1) (W (h x) (h x)) (W (h y) (h y))
      (W (h x) (h y)) ((r y-r x)/2)
    ∑ j ∈ Finset.range m, f j = V n y - V n x := by
  intro n f
  have hn : 1 < n := by dsimp [n]; exact_mod_cast (by omega : 1 < m+1)
  have e : ∑ j ∈ Finset.range m, (f j+f (m-1-j)) =
      2*(V n y-V n x) := by
    calc
      _ = ∑ _j ∈ Finset.range m,
          ((n-2)*(W (h y) (h y)-W (h x) (h x))/(n-1)-2*((r y-r x)/2)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hjm : j ≤ m-1 := by omega
        dsimp only [f]
        rw [Nat.cast_sub hjm, Nat.cast_sub hm, Nat.cast_one,
          show (m:ℝ)-1-j+1 = n-(j+1) by dsimp [n]; ring]
        exact pair_sum _ _ _ _ _ _ hn
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, show (m:ℝ) = n-1 by dsimp [n]; ring]
        unfold V
        have p : n-1 ≠ 0 := by linarith
        field_simp
        ring
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect] at e
  linarith

theorem left_gap (n : ℝ) (hn : 12 ≤ n) : n/100 ≤ V n (1/3)-V n (1/4) := by
  norm_num [V, W, h, r, B, A]
  linarith

theorem right_gap (n : ℝ) (hn : 12 ≤ n) : n/100 ≤ V n (1/3)-V n (1/2) := by
  norm_num [V, W, h, r, B, A]
  linarith

theorem useful (q u : ℝ) (l : 64/289 ≤ q) (p : q ≤ 16/25) (v : u ≤ 16/25) :
    11/100 ≤ q*(B-q-A*u) := by
  unfold A B
  have g : 51/100 ≤ 65/48-q-1811/6144*u := by linarith
  nlinarith [mul_nonneg (show 0 ≤ q by linarith) (sub_nonneg.mpr g)]

theorem weight_bound (p q v w : ℝ) (hp : p ≤ 1) (hv : 0 < v) (hw : 0 ≤ w)
    (e : v*q=w*p) : q ≤ w/v := by
  rw [le_div_iff₀ hv]
  nlinarith [mul_nonneg hw (sub_nonneg.mpr hp)]

theorem discovery_sum (k : ℕ) :
    ∑ j ∈ Finset.range k, (2*j+1) = k^2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

theorem grid_gap (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/3) :
    4/5*(y-x)^2 ≤ r y-r x := by
  have p : (1+y^2)*(1+x^2) ≤ 5/4 := by
    have a : 1+y^2 ≤ 10/9 := by nlinarith
    have b : 1+x^2 ≤ 10/9 := by nlinarith
    nlinarith [mul_le_mul a b (by positivity) (by norm_num)]
  have q : 4/5*(y-x)^2*((1+y^2)*(1+x^2)) ≤ y^2-x^2 := by
    nlinarith [mul_le_mul_of_nonneg_left p (sq_nonneg (y-x)), mul_nonneg hx (sub_nonneg.mpr hxy)]
  unfold r
  field_simp
  nlinarith only [q]

theorem selection_floor (n v u d : ℝ) (hn : 12 ≤ n) (hv : 16/25*u ≤ v)
    (hu : 4/5*d^2 ≤ u) : d^2/16 ≤ (n-2)*v/(n-1)-u/2 := by
  have p : 0 < n-1 := by linarith
  rw [le_sub_iff_add_le, le_div_iff₀ p]
  have a := mul_nonneg (show 0 ≤ n-2 by linarith) (sub_nonneg.mpr hv)
  have b := mul_nonneg (show 0 ≤ 7*n/50-39/50 by linarith) (sub_nonneg.mpr hu)
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg d)]

theorem all_counts (n i X Y Z c d : ℝ) (hn : 12 ≤ n) (hi : 1 ≤ i) (hi' : i ≤ n-1)
    (a : d ≤ (n-2)*(Z-X)/(n-1)-c) (b : d ≤ (n-2)*(Y-Z)/(n-1)-c) :
    d ≤ delta n i X Y Z c := by
  have p : 0 < n-1 := by linarith
  rw [le_sub_iff_add_le, le_div_iff₀ p] at a b
  unfold delta
  rw [le_sub_iff_add_le, le_div_iff₀ p]
  apply le_of_mul_le_mul_left _ (show 0 < n-2 by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ n-1-i by linarith),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hi)]

end
end ShearSeed
