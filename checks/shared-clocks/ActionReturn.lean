import Mathlib
namespace ActionReturn

theorem undo (c s x y : ℝ) (h : c^2+s^2=1) :
    c*(c*x+s*y)-s*(-s*x+c*y)=x ∧ s*(c*x+s*y)+c*(-s*x+c*y)=y := by
  constructor
  · linear_combination x*h
  · linear_combination y*h

theorem energy (c s x y : ℝ) (h : c^2+s^2=1) :
    (c*x+s*y)^2+(-s*x+c*y)^2=x^2+y^2 := by
  linear_combination (x^2+y^2)*h

theorem variance (r T : ℝ) (n : ℕ) :
    r*(T*(1-r^n))+(1-r)*T=T*(1-r^(n+1)) := by
  rw [pow_succ]
  ring

theorem target (r T E : ℝ) (hr : 0 < r) :
    T*(1-r) ≤ E*r ↔ T*(1/r-1) ≤ E := by
  rw [show 1/r-1 = (1-r)/r by field_simp, ← mul_div_assoc, div_le_iff₀ hr]

theorem lapse (r T E N : ℝ) (hn : 0 < N) :
    (T/N)*(1-r) ≤ (E/N)*r ↔ T*(1-r) ≤ E*r := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn]

theorem octave (T z : ℝ) :
    T*(z^2-1)-2*(T*(z-1))=T*(z-1)^2 := by ring

theorem extra (T z : ℝ) (ht : 0 < T) (hz : 1 < z) :
    2*(T*(z-1)) < T*(z^2-1) := by
  apply sub_pos.mp
  rw [octave]
  exact mul_pos ht (pow_pos (sub_pos.mpr hz) _)

theorem penalty (T z : ℝ) :
    3*(T*(z^2-1))/2 - (T*(z-1)+T*(z^2-1))=T*(z-1)^2/2 := by ring

theorem forced (E F A B : ℝ) (ha : A ≤ E) (hb : B ≤ F)
    (cap : E+F ≤ A+B) : E=A ∧ F=B := by
  constructor <;> linarith

theorem reciprocal (r d : ℝ) (hr : 0 < r) :
    1/r-1=d ↔ r*(1+d)=1 := by
  rw [sub_eq_iff_eq_add, div_eq_iff hr.ne']
  constructor <;> intro h <;> nlinarith

theorem memory (d : ℝ) (hd : 0 < d) :
    (1/(1+d))^2 < 1/(1+2*d) := by
  rw [div_pow, one_pow, one_div_lt_one_div (by positivity) (by positivity)]
  nlinarith [sq_pos_of_pos hd]

theorem shared (T d u t : ℝ) (hu : 0 < u) :
    T*(d*(u*t))/u = T*d*t := by
  field_simp

theorem gram (r : ℝ) (i j : ℕ) (h : i ≤ j) :
    r^i*r^j + (1-r^2)*(∑ k ∈ Finset.range i, r^(i-1-k)*r^(j-1-k)) =
      r^(j-i) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Finset.sum_range_succ', pow_succ, pow_succ]
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [show (∑ k ∈ Finset.range i, r^(i-(k+1))*r^(j-(k+1))) =
          ∑ k ∈ Finset.range i, r^(i-1-k)*r^(j-1-k) by
            apply Finset.sum_congr rfl
            intro k _
            rw [show i-(k+1)=i-1-k by omega, show j-(k+1)=j-1-k by omega]]
      linear_combination ih j (by omega)

theorem separated (d : ℝ) (hd : 0 < d) (k : ℕ) (hk : 1 ≤ k) :
    2-2/Real.sqrt (1+d) ≤ 2-2/Real.sqrt (1+d*k) := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (Real.sqrt_le_sqrt (by nlinarith))


theorem rankBudget (n r d h : ℝ) (hn : 0 < n) (hr : 0 ≤ r) (hd : 0 < d)
    (hh : 0 ≤ h) (sq : ℝ) (cs : n^2 ≤ r*sq)
    (bound : sq ≤ n*(1+2*h/d)) :
    n/(1+2*h/d) ≤ r := by
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hn
  calc
    n*n = n^2 := by ring
    _ ≤ r * sq := cs
    _ ≤ r*(n*(1+2*h/d)) := mul_le_mul_of_nonneg_left bound hr
    _ = _ := by ring


end ActionReturn
