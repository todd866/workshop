import Mathlib

/-! An exact sign test on a folded simple random walk. No continuum approximation. -/
namespace RadialFold
noncomputable section

def walk : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, g, x => g x
  | n+1, g, x => (walk n g (x-1) + walk n g (x+1))/2

def mirror (g : ℤ → ℝ) (b : ℤ) : Prop := ∀ x, g (2*b-x) = -g x

theorem reflected {g : ℤ → ℝ} {b : ℤ} (h : mirror g b) (n : ℕ) :
    mirror (walk n g) b := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x
    rw [walk, walk, show 2*b-x-1=2*b-(x+1) by ring,
        show 2*b-x+1=2*b-(x-1) by ring, ih, ih]
    ring

theorem wall {g : ℤ → ℝ} {b : ℤ} (h : mirror g b) (n : ℕ) :
    walk n g b = 0 := by
  have e := reflected h n b
  rw [show 2*b-b=b by ring] at e
  linarith

def survival (l : ℤ) : ℕ → ℤ → ℝ
  | 0, x => if 0 < x ∧ x < l then 1 else 0
  | n+1, x => if 0 < x ∧ x < l
      then (survival l n (x-1)+survival l n (x+1))/2 else 0

theorem heat_bound {g : ℤ → ℝ} {l : ℤ} (left : mirror g 0) (right : mirror g l)
    (unit : ∀ x, 0 < x → x < l → |g x| ≤ 1) (n : ℕ) :
    ∀ x, 0 ≤ x → x ≤ l → |walk n g x| ≤ survival l n x := by
  induction n with
  | zero =>
    intro x hx hl
    by_cases h : 0 < x ∧ x < l
    · simpa [walk, survival, h] using unit x h.1 h.2
    rcases (show x = 0 ∨ x = l by omega) with rfl|rfl
    · rw [wall left]
      simp [survival]
    · rw [wall right]
      simp [survival]
  | succ n ih =>
    intro x hx hl
    by_cases h : 0 < x ∧ x < l
    · rw [walk, survival, ite_eq_left h, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
        (add_le_add (ih (x-1) (by omega) (by omega)) (ih (x+1) (by omega) (by omega))))
        (by norm_num)
    rcases (show x = 0 ∨ x = l by omega) with rfl|rfl
    · rw [wall left]
      simp [survival]
    · rw [wall right]
      simp [survival]

theorem heat_attained {s : ℤ → ℝ} {l : ℤ} (left : mirror s 0) (right : mirror s l)
    (plateau : ∀ x, 0 < x → x < l → s x = 1) (n : ℕ) :
    ∀ x, 0 ≤ x → x ≤ l → walk n s x = survival l n x := by
  induction n with
  | zero =>
    intro x hx hl
    by_cases h : 0 < x ∧ x < l
    · simpa [walk, survival, h] using plateau x h.1 h.2
    rcases (show x = 0 ∨ x = l by omega) with rfl|rfl
    · rw [wall left]
      simp [survival]
    · rw [wall right]
      simp [survival]
  | succ n ih =>
    intro x hx hl
    by_cases h : 0 < x ∧ x < l
    · rw [walk, survival, ite_eq_left h, ih (x-1) (by omega) (by omega),
          ih (x+1) (by omega) (by omega)]
    rcases (show x = 0 ∨ x = l by omega) with rfl|rfl
    · rw [wall left]
      simp [survival]
    · rw [wall right]
      simp [survival]

/-- The best binary detector on the shifted endpoint, for each starting cell. -/
theorem best_test {s g : ℤ → ℝ} {l : ℤ} (sl : mirror s 0) (sr : mirror s l)
    (plateau : ∀ x, 0 < x → x < l → s x = 1)
    (gl : mirror g 0) (gr : mirror g l) (hg : ∀ x, 0 < x → x < l → |g x| ≤ 1)
    (n : ℕ) (x : ℤ) (hx : 0 ≤ x) (hl : x ≤ l) :
    |walk n g x| ≤ walk n s x := by
  rw [heat_attained sl sr plateau n x hx hl]
  exact heat_bound gl gr hg n x hx hl

def contrast (f : ℤ → ℝ) (x : ℤ) := (f x - f (-x))/2

theorem contrast_walls {f : ℤ → ℝ} {l : ℤ} (periodic : ∀ x, f (x+2*l)=f x) :
    mirror (contrast f) 0 ∧ mirror (contrast f) l := by
  constructor
  · intro x
    simp [contrast]
    ring
  · intro x
    unfold contrast
    rw [show 2*l-x= -x+2*l by ring, periodic,
      show -(-x+2*l)=x-2*l by ring, ← periodic (x-2*l), sub_add_cancel]
    ring

theorem contrast_bound {f : ℤ → ℝ} (h : ∀ x, |f x| ≤ 1) (x : ℤ) :
    |contrast f x| ≤ 1 := by
  rw [contrast, abs_le]
  constructor <;> linarith [(abs_le.mp (h x)).1, (abs_le.mp (h x)).2,
    (abs_le.mp (h (-x))).1, (abs_le.mp (h (-x))).2]

def polarity (x : ℝ) := x / |x|
def sense (l x : ℤ) := polarity (Real.sin ((x:ℝ) / (l:ℝ) * Real.pi))

theorem polarity_neg (x : ℝ) : polarity (-x) = -polarity x := by
  simp [polarity, neg_div]

theorem sense_conditions (l : ℤ) (hl : 0 < l) :
    mirror (sense l) 0 ∧ mirror (sense l) l ∧
    (∀ x, 0 < x → x < l → sense l x = 1) := by
  have hp : 0 < (l:ℝ) := by exact_mod_cast hl
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp [sense, neg_div, polarity_neg]
  · intro x
    unfold sense
    push_cast
    rw [show (2*(l:ℝ)-(x:ℝ))/l*Real.pi = -((x:ℝ)/l*Real.pi) + 2*Real.pi by
      field_simp; ring, Real.sin_add_two_pi, Real.sin_neg, polarity_neg]
  · intro x hx hxl
    have h1 : 0 < (x:ℝ) := by exact_mod_cast hx
    have h2 : (x:ℝ) / l < 1 := (div_lt_one hp).mpr (by exact_mod_cast hxl)
    have ht := Real.sin_pos_of_pos_of_lt_pi
      (show 0 < (x:ℝ)/l*Real.pi by positivity)
      (mul_lt_of_lt_one_left Real.pi_pos h2)
    unfold sense polarity
    rw [abs_of_pos ht, div_self ht.ne']

theorem folded_optimal {f : ℤ → ℝ} {l : ℤ} (hl : 0 < l)
    (periodic : ∀ x, f (x+2*l)=f x) (h : ∀ x, |f x| ≤ 1)
    (n : ℕ) (x : ℤ) (hx : 0 ≤ x) (hxl : x ≤ l) :
    |walk n (contrast f) x| ≤ walk n (sense l) x ∧
    walk n (sense l) x = survival l n x := by
  obtain ⟨sl, sr, sp⟩ := sense_conditions l hl
  obtain ⟨gl, gr⟩ := contrast_walls periodic
  exact ⟨best_test sl sr sp gl gr (fun i _ _ => contrast_bound h i) n x hx hxl,
         heat_attained sl sr sp n x hx hxl⟩

theorem survival_le_one (l : ℤ) (n : ℕ) (x : ℤ) : survival l n x ≤ 1 := by
  induction n generalizing x with
  | zero => rw [survival]; split <;> norm_num
  | succ n ih =>
    rw [survival]
    split
    · linarith [ih (x-1), ih (x+1)]
    · norm_num

/-- The barrier x(l-x) loses exactly one under an interior step. -/
theorem walk_budget (l : ℤ) (n : ℕ) (x : ℤ) (hx : 0 ≤ x) (hl : x ≤ l) :
    ((n:ℝ)+1)*survival l n x ≤ (x:ℝ)*(l-x) := by
  have base (y : ℤ) (hy : 0 ≤ y) (hyl : y ≤ l) : 0 ≤ (y:ℝ)*(l-y) := by
    exact mul_nonneg (by exact_mod_cast hy) (sub_nonneg.mpr (by exact_mod_cast hyl))
  induction n generalizing x with
  | zero =>
    rw [survival]
    split
    · rename_i h
      have h1 : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
      have h2 : 1 ≤ (l:ℝ)-x := by exact_mod_cast (show 1 ≤ l-x by omega)
      simpa using mul_le_mul h1 h2 (by norm_num) (by linarith)
    · simpa using base x hx hl
  | succ n ih =>
    by_cases h : 0 < x ∧ x < l
    · have ha := ih (x-1) (by omega) (by omega)
      have hb := ih (x+1) (by omega) (by omega)
      have top := survival_le_one l (n+1) x
      rw [survival, ite_eq_left h] at top ⊢
      push_cast at ha hb ⊢
      linarith
    · rw [survival, ite_eq_right h, mul_zero]
      exact base x hx hl

theorem folded_ceiling {f : ℤ → ℝ} {l : ℤ} (hl : 0 < l)
    (periodic : ∀ x, f (x+2*l)=f x) (h : ∀ x, |f x| ≤ 1)
    (n : ℕ) (x : ℤ) (hx : 0 ≤ x) (hxl : x ≤ l) :
    4*((n:ℝ)+1)*|walk n (contrast f) x| ≤ (l:ℝ)^2 := by
  obtain ⟨bound, attained⟩ := folded_optimal hl periodic h n x hx hxl
  rw [attained] at bound
  have e := mul_le_mul_of_nonneg_left bound (show 0 ≤ (n:ℝ)+1 by positivity)
  nlinarith [walk_budget l n x hx hxl, sq_nonneg ((l:ℝ)-2*x)]

end
end RadialFold

#print axioms RadialFold.folded_optimal
#print axioms RadialFold.walk_budget
#print axioms RadialFold.folded_ceiling
