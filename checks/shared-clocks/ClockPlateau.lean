import Mathlib

/-! A uniform untimed readout bound for a dyadic receiver block.
The radial spectrum and its physical interpretation are in CLOCK_PLATEAU.md. -/
namespace ClockPlateau
noncomputable section
open Complex

def t (x : ℝ) := Real.cos x / (2*Real.sin x)
def w (x : ℝ) : ℂ := (1:ℂ)/2 + (t x : ℂ)*I

theorem sin_pos (x : ℝ) (hx : 0 < x) (hu : x ≤ Real.pi/2) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi hx (by linarith)

theorem t_bounds (x : ℝ) (hx : 0 < x) (hu : x ≤ Real.pi/2) :
    0 ≤ t x ∧ 2*t x ≤ 1/x := by
  have hs := sin_pos x hx hu
  have hc := Real.cos_nonneg_of_mem_Icc (x := x) ⟨by linarith, hu⟩
  unfold t
  constructor
  · positivity
  have hl : x * Real.cos x ≤ Real.sin x := by
    rcases hc.eq_or_lt with h|h
    · rw [← h, mul_zero]
      exact hs.le
    rcases hu.eq_or_lt with he|he
    · rw [he, Real.cos_pi_div_two] at h
      exact False.elim (lt_irrefl _ h)
    have hh := Real.le_tan hx.le he
    rw [Real.tan_eq_sin_div_cos] at hh
    exact (le_div_iff₀ h).mp hh
  field_simp
  linarith

theorem t_decreasing (x y : ℝ) (hy : 0 < y) (hle : y ≤ x) (hu : x ≤ Real.pi/2) :
    t x ≤ t y := by
  have hs := sin_pos x (hy.trans_le hle) hu
  have ht := sin_pos y hy (hle.trans hu)
  have hp := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hle)
    (show x-y ≤ Real.pi by linarith)
  rw [Real.sin_sub] at hp
  unfold t
  field_simp
  linarith

theorem telescope_factor (x : ℝ) (hx : 0 < x) (hu : x ≤ Real.pi/2) :
    w x * (1 - Complex.exp (↑(2*x:ℝ)*I)) = 1 := by
  have hs := sin_pos x hx hu
  rw [Complex.exp_ofReal_mul_I, Real.sin_two_mul, Real.cos_two_mul']
  unfold w t
  rw [show (1:ℂ)/2 = ((1/2:ℝ):ℂ) by push_cast; rfl]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, mul_zero,
      mul_one, zero_sub, sub_zero, add_zero, zero_add] <;>
    field_simp <;> nlinarith [Real.sin_sq_add_cos_sq x, congrArg
      (fun a : ℝ => a * Real.cos x) (Real.sin_sq_add_cos_sq x)]

theorem endpoint (x : ℝ) (hp : 0 ≤ t x) :
    ‖w x‖ ≤ 1/2+t x ∧ ‖1-w x‖ ≤ 1/2+t x := by
  have hg : ‖(t x:ℂ)*I‖ = t x := by simp [norm_real, abs_of_nonneg hp]
  unfold w
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [hg]
    norm_num
  · rw [show 1-((1:ℂ)/2+(t x:ℂ)*I) = 1/2-(t x:ℂ)*I by ring]
    refine (norm_sub_le _ _).trans ?_
    rw [hg]
    norm_num

theorem difference (x y : ℝ) (hle : t x ≤ t y) : ‖w y-w x‖ = t y-t x := by
  rw [show w y-w x = ((t y-t x : ℝ):ℂ)*I by unfold w; push_cast; ring]
  rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)]

/-- d is the half-increment of the phase. Its last value may repeat
the last real step. Summation by parts in the Kuzmin–Landau argument. -/
theorem prefix_bound (n : ℕ) (z : ℕ → ℂ) (d : ℕ → ℝ)
    (unit : ∀ j ≤ n, ‖z j‖ = 1)
    (pos : ∀ j ≤ n, 0 < d j) (upper : ∀ j ≤ n, d j ≤ Real.pi/2)
    (dec : ∀ j < n, d (j+1) ≤ d j)
    (step : ∀ j < n, z (j+1) = Complex.exp (↑(2*d j : ℝ)*I)*z j) :
    ‖(∑ j ∈ Finset.range n, z j) + w (d n)*z n‖ ≤ 1/2+t (d n) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,zero_add,norm_mul,unit 0 le_rfl,mul_one]
    exact (endpoint _ (t_bounds _ (pos _ le_rfl) (upper _ le_rfl)).1).1
  | succ n ih =>
    have h0 := ih (fun j hj => unit j (by omega)) (fun j hj => pos j (by omega))
      (fun j hj => upper j (by omega)) (fun j hj => dec j (by omega))
      (fun j hj => step j (by omega))
    have hp := t_decreasing _ _ (pos (n+1) le_rfl) (dec n (by omega)) (upper n (by omega))
    have h1 : w (d n)*(z n-z (n+1)) = z n := by
      rw [step n (by omega), ← one_sub_mul, ← mul_assoc,
        telescope_factor _ (pos n (by omega)) (upper n (by omega)), one_mul]
    rw [Finset.sum_range_succ, show (∑ j ∈ Finset.range n, z j) + z n + w (d (n+1))*z (n+1) =
      ((∑ j ∈ Finset.range n, z j) + w (d n)*z n) +
        (w (d (n+1))-w (d n))*z (n+1) by linear_combination -h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (w _ - w _), difference _ _ hp, unit _ le_rfl, mul_one]
    linarith

theorem sum_bound (n : ℕ) (z : ℕ → ℂ) (d : ℕ → ℝ)
    (unit : ∀ j ≤ n, ‖z j‖ = 1)
    (pos : ∀ j ≤ n, 0 < d j) (upper : ∀ j ≤ n, d j ≤ Real.pi/2)
    (dec : ∀ j < n, d (j+1) ≤ d j)
    (step : ∀ j < n, z (j+1) = Complex.exp (↑(2*d j : ℝ)*I)*z j) :
    ‖∑ j ∈ Finset.range (n+1), z j‖ ≤ 1 + 1/d n := by
  have hp := prefix_bound n z d unit pos upper dec step
  obtain ⟨ht,hb⟩ := t_bounds _ (pos n le_rfl) (upper n le_rfl)
  have he := (endpoint _ ht).2
  rw [Finset.sum_range_succ, show (∑ j ∈ Finset.range n, z j) + z n =
      ((∑ j ∈ Finset.range n, z j) + w (d n)*z n) + (1-w (d n))*z n by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (1 - w _), unit _ le_rfl, mul_one]
  linarith

theorem band (N B L v : ℝ) (hn : 2 ≤ N) (hb : B^2 = (N+1)^2/4 + 3*N/2)
    (hp : 0 < B) (hl : -N ≤ 2*L) (hu : 2*L ≤ 5*N/4)
    (hv : v^2 = B^2+2*L) (hz : 0 ≤ v) :
    3*B/4 ≤ v ∧ v ≤ 5*B/4 ∧ N/2 ≤ v ∧ N/2 ≤ B := by
  have h : 5*N/2 ≤ B^2 := by nlinarith [sq_nonneg (N-1)]
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

theorem half_step (B D x a b : ℝ) (hb : 0 < B) (hd : 0 < D) (hx : 0 < x)
    (ha : 3*B/4 ≤ a) (ha' : a ≤ 5*B/4) (hc : 3*B/4 ≤ b) (hc' : b ≤ 5*B/4)
    (eq : b^2 - a^2 = 4/D) :
    4*x/(5*D) ≤ B*x*(b-a)/2 ∧ B*x*(b-a)/2 ≤ 4*x/(3*D) ∧ a < b := by
  have hp : 0 < a+b := by linarith
  have he : B*x*(b-a)/2 = 2*B*x / (D*(a+b)) := by
    field_simp at eq ⊢
    linear_combination eq
  rw [he]
  have h1 : 0 < 4/D := by positivity
  refine ⟨?_,?_,?_⟩
  · field_simp
    linarith
  · field_simp
    linarith
  · nlinarith

theorem decreasing_steps (a b c : ℝ) (ha : 0 < a) (hc : a < b)
    (eq : c^2-b^2 = b^2-a^2) : c-b ≤ b-a := by
  by_contra! h
  nlinarith [sq_nonneg (a-b)]

def wave (B x v : ℝ) := Complex.exp (↑(B*x*v)*I)

/-- The extra frequency at n+1 only bounds the last unused step. -/
theorem block (n : ℕ) (B D x : ℝ) (v : ℕ → ℝ)
    (hb : 0 < B) (hd : 0 < D)
    (hx : 0 < x) (hw : x ≤ 3*Real.pi*D/8)
    (bounds : ∀ j ≤ n+1, 3*B/4 ≤ v j ∧ v j ≤ 5*B/4)
    (diff : ∀ j ≤ n, v (j+1)^2 - v j^2 = 4/D) :
    ‖∑ j ∈ Finset.range (n+1), wave B x (v j)‖ / D ≤ 1/D + 5/(4*x) := by
  let d := fun j : ℕ => B*x*(v (j+1)-v j)/2
  have hh (j : ℕ) (hj : j ≤ n) : 4*x/(5*D) ≤ d j ∧ d j ≤ 4*x/(3*D) ∧ v j < v (j+1) := by
    obtain ⟨h,h'⟩ := bounds j (by omega)
    obtain ⟨k,k'⟩ := bounds (j+1) (by omega)
    exact half_step B D x _ _ hb hd hx h h' k k' (diff j hj)
  have hu : 4*x/(3*D) ≤ Real.pi/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hpos : 0 < 4*x/(5*D) := by positivity
  have dec (j : ℕ) (hj : j < n) : d (j+1) ≤ d j := by
    have h := decreasing_steps (v j) (v (j+1)) (v (j+1+1))
      (by linarith [(bounds j (by omega)).1]) (hh j (by omega)).2.2
      ((diff (j+1) hj).trans (diff j (by omega)).symm)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by norm_num)
  have hs (j : ℕ) (_hj : j < n) :
      wave B x (v (j+1)) = Complex.exp (↑(2*d j : ℝ)*I) * wave B x (v j) := by
    unfold wave
    rw [← Complex.exp_add]
    dsimp [d]
    push_cast
    congr 1
    ring
  have h := sum_bound n (fun j => wave B x (v j)) d
    (fun _ _ => Complex.norm_exp_ofReal_mul_I _)
    (fun j hj => hpos.trans_le (hh j hj).1) (fun j hj => (hh j hj).2.1.trans hu) dec hs
  have hi := one_div_le_one_div_of_le hpos (hh n le_rfl).1
  rw [div_le_iff₀ hd]
  have heq : (1/D+5/(4*x))*D = 1+1/(4*x/(5*D)) := by field_simp
  rw [heq]
  exact h.trans (by linarith)

/-- At the j-th node the signed weighted sum in the chosen block is
(2j+1)/D - 1. The rest of the angular momenta are fixed. -/
def label (D r : ℝ) (j : ℕ) := r + (2*(j:ℝ)+1)/D - 1

theorem digits (D r : ℝ) (j : ℕ) :
    label (2*D) r (2*j) = label D r j - 1/(2*D) ∧
    label (2*D) r (2*j+1) = label D r j + 1/(2*D) := by
  unfold label
  push_cast
  by_cases h : D = 0
  · simp [h]
  constructor <;> field_simp <;> ring

theorem label_bounds (N R D r : ℝ) (j : ℕ) (hn : 2 ≤ N) (hr : 2*R ≤ N)
    (hd : 4 ≤ D) (hv : (j:ℝ) ≤ D) (hs : 1-R ≤ r) (ht : r ≤ R-1) :
    -N ≤ 2*label D r j ∧ 2*label D r j ≤ 5*N/4 := by
  have h : 0 < D := by linarith
  have hu : (2*(j:ℝ)+1)/D ≤ 2+1/4 := by
    rw [div_le_iff₀ h]
    linarith
  have hl : 0 ≤ (2*(j:ℝ)+1)/D := by positivity
  unfold label
  constructor <;> linarith

theorem dyadic_read (n : ℕ) (N R D B r x : ℝ)
    (hn : 2 ≤ N) (hr : 2*R ≤ N) (hd : 4 ≤ D) (he : D = n+1)
    (hs : 1-R ≤ r) (ht : r ≤ R-1) (hb : B^2 = (N+1)^2/4 + 3*N/2) (hp : 0 < B)
    (hx : 0 < x) (hw : x ≤ 3*Real.pi*D/8) :
    ‖∑ j ∈ Finset.range (n+1), wave B x (Real.sqrt (B^2+2*label D r j))‖ / D ≤
      1/D + 5/(4*x) := by
  have hh (j : ℕ) (hj : j ≤ n+1) := label_bounds N R D r j hn hr hd
    (by rw [he]; exact_mod_cast hj) hs ht
  have hv (j : ℕ) (hj : j ≤ n+1) : Real.sqrt (B^2+2*label D r j)^2 = B^2+2*label D r j :=
    Real.sq_sqrt (by nlinarith [(hh j hj).1])
  apply block n B D x (fun j => Real.sqrt (B^2+2*label D r j)) hp (by linarith) hx hw
  · intro j hj
    obtain ⟨hl,hu⟩ := hh j hj
    obtain ⟨h1,h2,_⟩ := band _ _ _ _ hn hb hp hl hu (hv j hj) (Real.sqrt_nonneg _)
    exact ⟨h1,h2⟩
  · intro j hj
    rw [hv (j+1) (by omega), hv j (by omega)]
    unfold label
    push_cast
    ring

theorem excess (B v ω : ℝ) (hp : 0 < B) :
    ω*(1+B) + ω*(v^2-B^2)/(2*B) - ω*(1+v) = ω*(v-B)^2/(2*B) := by
  field_simp
  ring

theorem radial_error (B v N L p ω : ℝ) (hn : 0 < N) (hb : N/2 ≤ B) (hv : N/2 ≤ v)
    (hd : v^2 = B^2+2*L) (hw : 0 < ω) (hp : 2*ω*p ≤ ω*(v-B)^2/(2*B)) :
    4*p ≤ 8*L^2/N^3 := by
  have ht : 0 < B := by linarith
  have h1 : 4*p ≤ (v-B)^2/B := by
    field_simp at hp ⊢
    linarith
  have h2 : N^2*(v-B)^2 ≤ 4*L^2 := by
    calc
      _ ≤ (v+B)^2*(v-B)^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = 4*L^2 := by rw [← mul_pow, show (v+B)*(v-B) = 2*L by nlinarith]; ring
  refine h1.trans ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h2 hn.le, mul_le_mul_of_nonneg_right hb (sq_nonneg L)]

theorem perturbation (B a b u v : ℝ) (hb : 0 < B)
    (ha : 3*B/4 ≤ a) (hc : 3*B/4 ≤ b)
    (hu : a^2 = B^2+2*u) (hv : b^2 = B^2+2*v) :
    B*|a-b| ≤ 4/3*|u-v| := by
  have hh : (a+b)*|a-b| = 2*|u-v| := by
    rw [← abs_of_pos (show 0 < a+b by linarith), ← abs_mul,
      show (a+b)*(a-b) = 2*(u-v) by nlinarith, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_right (show 3*B/2 ≤ a+b by linarith) (abs_nonneg (a-b))]

/-- Algebra for the angular model and its stress covariance. -/
theorem metric (N a b z l : ℝ) (hn : 0 < N) (hz : 0 ≤ z)
    (hl : l^2 ≤ N*z/3) (hpos : 0 < a^2+b^2+z) :
    0 < N*(a^2+b^2)/4 + z + (a-b)*l := by
  have h1 : ((a-b)*l)^2 ≤ (2/3)*N*(a^2+b^2)*z := by
    rw [mul_pow]
    apply le_trans (mul_le_mul_of_nonneg_left hl (sq_nonneg (a-b)))
    nlinarith [mul_nonneg (mul_nonneg hn.le hz) (sq_nonneg (a+b))]
  have h2 := mul_nonneg (mul_nonneg hn.le hz) (show 0 ≤ a^2+b^2 by positivity)
  have ht : 0 < N*(a^2+b^2)/4 + z := by
    by_cases hr : z = 0
    · rw [hr,add_zero]
      exact div_pos (mul_pos hn (by linarith)) (by norm_num)
    exact add_pos_of_nonneg_of_pos (by positivity) (lt_of_le_of_ne hz (Ne.symm hr))
  by_contra! h
  by_cases h0 : N*z*(a^2+b^2) = 0
  · nlinarith
  nlinarith [sq_nonneg (N*(a^2+b^2)/4-z),
    mul_nonneg (show 0 ≤ -(N*(a^2+b^2)/4 + z + (a-b)*l) by linarith)
      (show 0 ≤ N*(a^2+b^2)/4 + z - (a-b)*l by linarith)]

def det (u v c : ℝ) := u*v-c^2

theorem transform (u v c a b d e : ℝ) :
    det (a^2*u + 2*a*b*c + b^2*v) (d^2*u + 2*d*e*c + e^2*v)
      (a*d*u+(a*e+b*d)*c+b*e*v) = (a*e-b*d)^2 * det u v c := by
  unfold det
  ring

theorem stress_rows (ξ : ℝ) :
    let β := 12*ξ - 3/2
    (β-2*ξ)-β*(1-4*ξ) = 16*ξ*(3*ξ-1/2) := by
  dsimp
  ring

theorem rotate (a b ω : ℝ) (h : a^2+b^2=1) (hw : 0 < ω) :
    a*a-(-ω*b)*(b/ω) = 1 := by field_simp; nlinarith [congrArg (fun z => ω*z) h]

theorem excess_det (B ω V : ℝ) :
    det (ω^2*(B+1)+V) (B+1) 0 - det (ω^2*(B+1)) (B+1) 0 = (B+1)*V := by
  unfold det
  ring

theorem noise (B ω s : ℝ) (hb : 1 < B) (hw : 0 < ω) :
    let V := ω^2*s/(B*(B-1))
    det (ω^2*(B+1)+V) (B+1) 0 / det (ω^2*(B+1)) (B+1) 0 - 1 =
      s/(B*(B^2-1)) := by
  have hp : 0 < B := by linarith
  have hg : 0 < B^2-1 := by nlinarith
  have hq : 0 < B-1 := by linarith
  dsimp [det]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  field_simp
  ring

/-- Given the spectral speed bound, convert a normalised stress
determinant excess into a limit on the probability of any changed port. -/
theorem registration (B ω V y p r : ℝ) (hb : 1 < B) (hw : 0 < ω)
    (hr : r = det (ω^2*(B+1)+V) (B+1) 0 / det (ω^2*(B+1)) (B+1) 0 - 1)
    (hs : p ≤ y^2 * V) : p ≤ (ω*y)^2*(B+1)*r := by
  have hp : 0 < B := by linarith
  refine hs.trans (le_of_eq ?_)
  rw [hr]
  unfold det
  norm_num
  field_simp
  ring

theorem age_volume (U B ω x ξ L : ℝ) (hb : 0 < B) (hw : 0 < ω) (hx : 0 < x)
    (hξ : ω^2 = 12*ξ-9/4) (ha : L = 3*B*x/ω) :
    2*ξ*(B+1) < ω*U ↔ (B+1)*(B*x/(2*L)+L/(8*B*x)) < U := by
  have he : (B+1)*(B*x/(2*L)+L/(8*B*x)) = 2*ξ*(B+1)/ω := by
    rw [ha]
    field_simp
    nlinarith [congrArg (fun z : ℝ => z*B) hξ]
  rw [he, div_lt_iff₀ hw, mul_comm U]

/-- For an orthogonal projection P onto joint failure, given a bound
for the ideal state b and the state-vector error, bound the real readout. -/
theorem failure {E : Type} [NormedAddCommGroup E] (P : E →+ E) (a b : E)
    (u ε : ℝ) (contract : ∀ z, ‖P z‖ ≤ ‖z‖)
    (ideal : ‖P b‖ ≤ u) (approx : ‖a-b‖ ≤ ε) :
    ‖P a‖^2 ≤ (u+ε)^2 := by
  have h : ‖P a‖ ≤ u+ε := by
    calc
      _ = ‖P b + P (a-b)‖ := by rw [← map_add, add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add ideal ((contract _).trans approx))
  exact pow_le_pow_left₀ (norm_nonneg _) h _

/-- The spectral estimate used for a changed outcome. -/
theorem unit_arc (r : ℝ) :
    ‖Complex.exp ((r:ℂ)*I) - 1‖ ≤ |r| := by
  have he : Complex.exp ((r:ℂ)*I) - 1 =
      Complex.exp (↑(r/2:ℝ)*I) * (Complex.exp (↑(r/2:ℝ)*I) -
        Complex.exp (↑(-(r/2):ℝ)*I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    rw [show (r:ℂ)/2*I+r/2*I = r*I by ring,
      show (r:ℂ)/2*I+ -(r/2)*I = 0 by ring, Complex.exp_zero]
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.sin_neg, Real.cos_neg]
  rw [show ((Real.cos (r/2):ℂ) + ↑(Real.sin (r/2))*I -
    (↑(Real.cos (r/2)) + ↑(-Real.sin (r/2))*I)) =
    (2:ℂ)*↑(Real.sin (r/2))*I by push_cast; ring]
  rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have hh : |Real.sin (r/2)| ≤ |r/2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  norm_num
  linarith

theorem example_interval (x : ℝ) (lo : 64 ≤ x) (hi : x ≤ 24576*Real.pi) :
    x ≤ 3*Real.pi*65536/8 ∧
    (2*(1/65536+5/(4*x)) + Real.sqrt (8*4/(3*64^3)))^2 < 21/10000 := by
  have hx : 0 < x := by linarith
  have hb : 5/(4*x) ≤ 5/256 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hs : Real.sqrt (8*4/(3*64^3)) ≤ 65/10000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  refine ⟨by linarith, ?_⟩
  have hv : 2*(1/65536+5/(4*x)) + Real.sqrt (8*4/(3*64^3)) ≤ 456/10000 := by linarith
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) hv 2) (by norm_num)

end
end ClockPlateau

#print axioms ClockPlateau.sin_pos
#print axioms ClockPlateau.t_bounds
#print axioms ClockPlateau.t_decreasing
#print axioms ClockPlateau.telescope_factor
#print axioms ClockPlateau.endpoint
#print axioms ClockPlateau.difference
#print axioms ClockPlateau.prefix_bound
#print axioms ClockPlateau.sum_bound
#print axioms ClockPlateau.band
#print axioms ClockPlateau.half_step
#print axioms ClockPlateau.decreasing_steps
#print axioms ClockPlateau.block
#print axioms ClockPlateau.digits
#print axioms ClockPlateau.label_bounds
#print axioms ClockPlateau.dyadic_read
#print axioms ClockPlateau.excess
#print axioms ClockPlateau.radial_error
#print axioms ClockPlateau.perturbation
#print axioms ClockPlateau.metric
#print axioms ClockPlateau.transform
#print axioms ClockPlateau.stress_rows
#print axioms ClockPlateau.rotate
#print axioms ClockPlateau.excess_det
#print axioms ClockPlateau.noise
#print axioms ClockPlateau.registration
#print axioms ClockPlateau.age_volume
#print axioms ClockPlateau.failure
#print axioms ClockPlateau.unit_arc
#print axioms ClockPlateau.example_interval
