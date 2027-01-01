import Mathlib

/-! Algebra for local pulse splitting and competition in SHEAR_TAP.md.
The random contact and integration arguments are separate. -/
namespace ShearTap
noncomputable section

def rotate (a b x y : ℝ) := (a*x-b*y, b*x+a*y)

theorem inverse (a b x y : ℝ) (h : a^2+b^2=1) :
    rotate a (-b) (rotate a b x y).1 (rotate a b x y).2 = (x,y) := by
  apply Prod.ext <;> simp only [rotate]
  · linear_combination x*h
  · linear_combination y*h

theorem energy (a b x y : ℝ) (h : a^2+b^2=1) :
    (rotate a b x y).1^2 + (rotate a b x y).2^2 = x^2+y^2 := by
  simp only [rotate]
  linear_combination (x^2+y^2)*h

theorem event (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : x ≠ 0) :
    0 < (rotate a b x 0).1 * (rotate a b x 0).2 := by
  simp only [rotate, mul_zero, sub_zero, add_zero]
  nlinarith [mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero hx)]

/-- The two surviving phase pairings, including the all-equal overlap. -/
theorem pairing {ι : Type*} [DecidableEq ι] (i j k l : ι)
    (balance : ∀ a : ι, (if a = i then 1 else 0 : ℕ) + (if a = l then 1 else 0)
      = (if a = j then 1 else 0) + (if a = k then 1 else 0))
    : (i=j ∧ k=l) ∨ (i=k ∧ j=l) := by
  have h := balance i
  have f := balance j
  have e := balance k
  by_cases ij : i = j
  · subst j
    left
    refine ⟨rfl, ?_⟩
    by_contra ne
    simp [ne] at e
  · right
    have ik : i = k := by
      by_contra ne
      simp [ij, ne] at h
    subst k
    refine ⟨rfl, ?_⟩
    by_contra ne
    simp [ne] at f

/-- Diagonal, distinct-event and crossed-event contributions after
summing the source weights. M is the mean number of emitted pulses. -/
theorem power {M D η z u : ℝ} (hm : 0 < M) :
    4/M^2 * (D*(M*u/4) + ((M*z/2)^2 - 9/16*(M*u/4))
      + D*η*((M/2)^2-9/16*(M*u/4))) =
    z^2 + ((D - 9/16*(1+D*η))/M)*u + D*η := by
  field_simp
  ring

theorem rate_moments (x y z : ℝ) (hs : x+y+z=0) (hv : x^2+y^2+z^2=3/32) :
    (1/2+x)+(1/2+y)+(1/2+z)=3/2 ∧
    (1/2+x)^2+(1/2+y)^2+(1/2+z)^2=27/32 := by
  constructor <;> nlinarith

theorem window {D : ℝ} (hd : 8 ≤ D) :
    D*(2*(1/D)/3-(1/D)^2/6) = 2/3-1/(6*D) := by
  have h : 0 < D := by linarith
  field_simp

theorem range_cost {D β : ℝ} (hd : 8 ≤ D) (defb : β = 2/3-1/(6*D)) :
    5/8 ≤ β ∧ β ≤ 2/3 ∧ 0 ≤ (D-9/16*(1+β))/(3*D) ∧
    (D-9/16*(1+β))/(3*D) ≤ 1/3 := by
  have h : 0 < D := by linarith
  have lo : 5/8 ≤ β := by
    have a : 1/(6*D) ≤ (1:ℝ)/24 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hi : β ≤ 2/3 := by linarith [show 0 < 1/(6*D) by positivity]
  exact ⟨lo, hi, div_nonneg (by linarith) (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

def work (z u A β g : ℝ) := 2*g*z - g^2*(z^2 + A*u + β)

theorem optimum {z u A β g : ℝ} (hp : 0 < z^2 + A*u + β) :
    work z u A β g ≤ z^2/(z^2 + A*u + β) := by
  unfold work
  rw [le_div_iff₀ hp]
  nlinarith [sq_nonneg (z - g*(z^2+A*u+β))]

theorem attained {z u A β : ℝ} (hp : 0 < z^2 + A*u + β) :
    work z u A β (z/(z^2+A*u+β)) = z^2/(z^2+A*u+β) := by
  unfold work
  field_simp
  ring

theorem tap {r h : ℝ} (lo : 1/6 ≤ r) (hi : r ≤ 1/4)
    (pos : 0 ≤ h) (rel : h^2=4*r*(1-r)) :
    74/100 ≤ h ∧ h ≤ 1 ∧ 0 ≤ h^2 ∧ h^2 ≤ 3/4 := by
  have a : 5/9 ≤ h^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ 1-r-1/6 by linarith)]
  have b : h^2 ≤ 3/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1-r-1/4 by linarith)]
  exact ⟨by nlinarith, by nlinarith, sq_nonneg _, b⟩

theorem solo {h A β r : ℝ}
    (hh : 74/100 ≤ h) (hs : h^2 ≤ 3/4) (hr : r ≤ 1/4)
    (ha : A ≤ 1/3) (hb : β ≤ 2/3) :
    1/100 + r/2 < work (h/2) (h^2/2) A β (1/2) := by
  have hd : A*h^2 ≤ 1/4 := by nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg h)]
  unfold work
  nlinarith [mul_nonneg (show 0 ≤ h-74/100 by linarith)
    (show 0 ≤ 8-h-74/100 by nlinarith)]

theorem together {h k A β r : ℝ} (hh : 74/100 ≤ h) (hk : 74/100 ≤ k)
    (hs : h^2 ≤ 3/4) (ht : k^2 ≤ 3/4) (hr : r ≤ 1/4)
    (ha : A ≤ 1/3) (hb : β ≤ 2/3) :
    3/13 + 1/100 + r/2 < work ((h+k)/2) ((h^2+k^2)/2) A β (1/2) := by
  have hd : A*(h^2+k^2) ≤ 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_right ha (add_nonneg (sq_nonneg h) (sq_nonneg k))]
  unfold work
  nlinarith [mul_nonneg (show 0 ≤ h+k-2*74/100 by linarith)
    (show 0 ≤ 8-h-k-2*74/100 by nlinarith)]

theorem free_ride {k A β : ℝ} (hs : k^2 ≤ 3/4) (ha : 0 ≤ A)
    (hb : 5/8 ≤ β) (g : ℝ) : work (k/2) (k^2/2) A β g ≤ 3/13 := by
  have hp : 0 < (k/2)^2+A*(k^2/2)+β := by
    nlinarith [mul_nonneg ha (sq_nonneg k)]
  apply (optimum hp).trans
  rw [div_le_iff₀ hp]
  nlinarith [mul_nonneg ha (sq_nonneg k)]

theorem no_contact {A β : ℝ} (hb : 0 ≤ β) (g : ℝ) : work 0 0 A β g ≤ 0 := by
  unfold work
  nlinarith [mul_nonneg hb (sq_nonneg g)]

theorem within_group {r : ℝ} (hr : 0 < r) (W : ℝ) : 1+W-r/2 < 1+W := by linarith

theorem between_groups {w a b c d : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1)
    (one : a + 1/100 < b) (two : c + 1/100 < d) :
    (1-w)*a+w*c+1/100 < (1-w)*b+w*d := by
  rcases hw.eq_or_lt with e|h
  · rw [← e]; linarith
  · nlinarith [mul_pos h (show 0 < d-c-1/100 by linarith),
      mul_nonneg (show 0 ≤ 1-w by linarith) (show 0 ≤ b-a-1/100 by linarith)]

theorem odds {W S : ℝ} (hW : 0 < W) (upper : W ≤ 2) (gap : W + 1/100 < S) :
    201/200 < S/W := by rw [lt_div_iff₀ hW]; linarith

theorem spread {O : ℕ → ℝ} (step : ∀ i, 201/200 * O i ≤ O (i+1)) (n : ℕ) :
    (201/200)^n * O 0 ≤ O n := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (step i)

theorem rare_bound {A β r h f : ℝ} (ha : 0 ≤ A) (hb : 0 < β) (hr : 0 < r)
    (hf : 0 < f) (rel : h^2 = 4*r*(1-r)) (g : ℝ) :
    work (h/f) (h^2/f) A β g < 4*r/(β*f^2) := by
  have hp : 0 < (h/f)^2 + A*(h^2/f) + β := by positivity
  apply lt_of_le_of_lt (optimum hp)
  calc
    _ ≤ (h/f)^2/β := div_le_div_of_nonneg_left (sq_nonneg _) hb
      (by linarith [sq_nonneg (h/f), show 0 ≤ A*(h^2/f) by positivity])
    _ = h^2/(β*f^2) := by field_simp
    _ < _ := div_lt_div_of_pos_right (by nlinarith) (by positivity)

/-- Jitter of at most one thousandth of a packet width. -/
theorem shifted_kernel {w ε : ℝ} (hw : 0 < w) (hu : w ≤ 1/8)
    (h : |ε - (2*w/3-w^2/6)| ≤ 2*w^2/3000) :
    (999/1000)^2 * (2*w/3-w^2/6) ≤ ε ∧ ε ≤ (1001/1000)*(2*w/3-w^2/6) := by
  rw [abs_le] at h
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hu hw.le]

theorem fixed_delay {z P y J : ℝ} (hz : z ≤ 1) (hp : P ≤ 2)
    (hy : 999/1000*z ≤ y) (hj : J ≤ 1001/1000*P) :
    z - P/4 - 3/2000 ≤ y-J/4 := by linarith

theorem best_delay {z P y J g : ℝ} (hp : 0 < P) (hy : 0 ≤ y) (hz : y ≤ z)
    (hj : (999/1000)^2 * P ≤ J) (bound : z^2 ≤ P) :
    2*g*y-g^2*J ≤ z^2/P + 3/1000 := by
  have hj' : 0 < J := by linarith
  have h : 2*g*y-g^2*J ≤ y^2/J := by
    rw [le_div_iff₀ hj']
    nlinarith [sq_nonneg (y-g*J)]
  apply h.trans
  calc
    y^2/J ≤ z^2/J := div_le_div_of_nonneg_right (by nlinarith) hj'.le
    _ ≤ z^2/((999/1000)^2*P) :=
      div_le_div_of_nonneg_left (sq_nonneg z) (by positivity) hj
    _ = ((1000:ℝ)/999)^2 * (z^2/P) := by ring
    _ ≤ z^2/P + 3/1000 := by
      have base : z^2/P ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
      linarith

theorem margin {W S V T : ℝ} (win : W+1/100 < S)
    (hs : S - 3/2000 ≤ T) (hw : V ≤ W+3/1000) :
    V + 1/200 < T := by linarith

theorem locked {D z P r : ℝ} (hd : 8 ≤ D) (hz : 74/100 ≤ z) (hz' : z ≤ 1)
    (hp : P ≤ z^2+1/4+2/3) (hr : r ≤ 1/4) :
    1/D < z-P/4-r/2 := by
  have h : 1/D ≤ (1:ℝ)/8 := by
    rw [div_le_iff₀ (by linarith : 0 < D)]
    linarith
  nlinarith

end
end ShearTap
