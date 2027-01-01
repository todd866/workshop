import Mathlib

/- Unit-inertia rotor admissions. The mechanical model, contact schedule
and cash interpretation are specified in CLOCK_RAY_UNION.md. -/
namespace RayUnion
noncomputable section

def gap (d t : ℝ) := d*t*Real.exp (-t)
def speed (d t : ℝ) := d*(1-t)*Real.exp (-t)

theorem gap_rate (d t : ℝ) :
    HasDerivAt (gap d) (speed d t) t := by
  unfold gap speed
  convert (((hasDerivAt_id' t).const_mul d).mul
    (hasDerivAt_id' t).neg.exp) using 1
  simp only [Pi.neg_apply]
  ring

theorem relative_law (d t : ℝ) :
    HasDerivAt (speed d) (-2*speed d t - gap d t) t := by
  unfold gap speed
  convert ((((hasDerivAt_id' t).const_sub 1).const_mul d).mul
    (hasDerivAt_id' t).neg.exp) using 1
  simp only [Pi.neg_apply]
  ring

theorem age_record (d t : ℝ) (hd : d ≠ 0) :
    gap d t / (gap d t + speed d t) = t := by
  have h : gap d t + speed d t = d * Real.exp (-t) := by
    unfold gap speed
    ring
  rw [h, div_eq_iff (mul_ne_zero hd (Real.exp_pos _).ne')]
  unfold gap
  ring

theorem initial_power (u μ d : ℝ) (hu : 0 < u) (hμ : 0 < μ) :
    (0 < u * (2*μ*speed d 0) ↔ 0 < d) := by
  simp only [speed, sub_zero, mul_one, neg_zero, Real.exp_zero]
  rw [← mul_assoc, mul_pos_iff_of_pos_left (by positivity)]

def held (m s : ℝ) := s^2 / (2*m)
def wave (m s r : ℝ) := m / (2*(m+1)) * (r-s/m)^2

theorem split (m s r : ℝ) (hm : 0 < m) :
    wave m s r + held (m+1) (s+r) = held m s + r^2/2 := by
  unfold wave held
  have h : 0 < m+1 := by positivity
  field_simp
  ring

theorem pair (m s a b : ℝ) (hm : 0 < m) (ha : a^2 = 1) (hb : b^2 = 1) :
    wave m s a + wave (m+1) (s+a) b + held (m+2) (s+a+b) =
      held m s + 1 := by
  rw [show m+2 = m+1+1 by ring, add_assoc,
    split (m+1) (s+a) b (by positivity), ← add_assoc, split m s a hm, ha, hb]
  ring

theorem unsigned (m : ℝ) : wave m 0 1 = wave m 0 (-1) := by
  simp [wave]

theorem balanced (m a : ℝ) (hm : 0 < m) (ha : a^2 = 1) :
    wave m 0 a + wave (m+1) a (-a) = 1 := by
  simpa [held] using pair m 0 a (-a) hm ha (by simpa using ha)

theorem repeated (m a : ℝ) (hm : 0 < m) (ha : a^2 = 1) :
    wave m 0 a + wave (m+1) a a = 1 - 2/(m+2) := by
  have h := pair m 0 a a hm ha ha
  rw [zero_add, held, show (a+a)^2 = 4 by nlinarith, held] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, zero_add] at h
  have hp : 0 < m+2 := by positivity
  rw [show 4 / (2*(m+2)) = 2/(m+2) by field_simp; ring] at h
  linarith

theorem energy_flux (d t : ℝ) :
    HasDerivAt (fun x => (gap d x ^ 2 + speed d x ^ 2)/2)
      (-2 * speed d t ^ 2) t := by
  convert ((((gap_rate d t).pow 2).add ((relative_law d t).pow 2)).div_const 2)
      using 1
  ring

theorem positive_tail (d t : ℝ) (hd : d ≠ 0) :
    0 < gap d t ^ 2 + speed d t ^ 2 := by
  have h : gap d t + speed d t ≠ 0 := by
    rw [show gap d t + speed d t = d*Real.exp (-t) by unfold gap speed; ring]
    exact mul_ne_zero hd (Real.exp_pos _).ne'
  by_cases hz : gap d t = 0
  · rw [hz, zero_add] at h
    have := sq_pos_of_ne_zero h
    linarith [sq_nonneg (gap d t)]
  · linarith [sq_pos_of_ne_zero hz, sq_nonneg (speed d t)]

def surplus (k s c : ℝ) := k - held (2*k+1) s - k*c

theorem balanced_budget (k c : ℝ) (hk : 0 < k) :
    0 < surplus k 0 c ↔ c < 1 := by
  simp only [surplus, held, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero]
  rw [sub_pos, mul_lt_iff_lt_one_right hk]

theorem error_budget (k s c : ℝ) (hk : 0 < k) (hs : s^2 = 4) :
    0 < surplus k s c ↔ 2 < k*(2*k+1)*(1-c) := by
  unfold surplus held
  rw [hs]
  have h : 0 < 2*k+1 := by positivity
  field_simp
  constructor <;> intro hh <;> nlinarith

theorem first_nine (k : ℝ) (hk : 0 < k) (hu : k ≤ 9) :
    k*(2*k+1)*(1-99/100) < 2 := by nlinarith

theorem thereafter (k : ℝ) (hk : 10 ≤ k) :
    2 < k*(2*k+1)*(1-99/100) := by nlinarith

/-- The entry is signed in the frame of the old port. -/
def steer (s : ℤ) := if 0 < s then (-1 : ℤ) else 1

theorem delayed (s a : ℤ) (hs : s = -2 ∨ s = 0 ∨ s = 2)
    (ha : a = -1 ∨ a = 1) :
    let z := s+a+steer s
    z = -2 ∨ z = 0 ∨ z = 2 := by
  unfold steer
  split <;> omega

/-- A binary decision tree precommits one action at each internal node.
Only the child with the opposite incoming sign can continue a tight prefix. -/
def survivors : ℕ → (List Bool → Bool) → ℕ
  | 0, _ => 1
  | n+1, choose =>
      (if choose [] then survivors n (fun h => choose (false :: h)) else 0) +
      (if choose [] then 0 else survivors n (fun h => choose (true :: h)))

theorem one_path (n : ℕ) (choose : List Bool → Bool) :
    survivors n choose = 1 := by
  induction n generalizing choose with
  | zero => rfl
  | succ n ih => simp only [survivors, ih]; split <;> decide

end
end RayUnion
