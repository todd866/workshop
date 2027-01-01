import RayPolar

/-! RayDetour. A finite packet can exclude every simple swap into a selected wiring.
The incidence model, controls and population interpretation are in CLOCK_RAY_DETOUR.md. -/
namespace RayDetour

open Set

theorem near (T v : ℝ) (ht : 0 < T) (hv : |v| * T ≤ 9/100)
    (e : ℝ → ℝ) (hc : Continuous e) (he : ∀ t ∈ Icc (0:ℝ) T, |e t| ≤ 1/10) :
    173/200*T < RayPolar.credit (fun t => v*t+e t) (19/20*T) := by
  refine RayPolar.win T ht _ (by fun_prop) ?_
  intro t hh
  have h := mul_le_mul_of_nonneg_left hh.2 (abs_nonneg v)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hh.1]
  linarith [he t hh]

theorem far (T v : ℝ) (ht : 0 < T) (hv : 8 ≤ |v| * T)
    (e : ℝ → ℝ) (hc : Continuous e) (he : ∀ t ∈ Icc (0:ℝ) T, |e t| ≤ 1/10) :
    RayPolar.credit (fun t => v*t+e t) T < 173/200*T := by
  have h := RayPolar.lose_signed T v 0 ht hv e hc (fun t hh => by linarith [he t hh])
  simpa using h

theorem tolerance (a b c d h : ℝ) (ha : |a| ≤ h/400) (hb : |b| ≤ h/400)
    (hc : |c| ≤ h/400) (hd : |d| ≤ h/400) :
    |(a+b)-(c+d)| ≤ h/100 := by
  rw [abs_le] at *
  constructor <;> linarith

theorem coincident (v h : ℝ) (hh : 0 < h) (hv : |v| ≤ h/100) :
    |v| * (9/h) ≤ 9/100 := by
  rw [← mul_div_assoc, div_le_iff₀ hh]
  linarith

theorem distinct (v d h : ℝ) (hh : 0 < h) (hd : h ≤ |d|)
    (hv : |v-d| ≤ h/100) : 8 ≤ |v| * (9/h) := by
  rw [← mul_div_assoc, le_div_iff₀ hh]
  linarith [abs_sub_abs_le_abs_sub d v, abs_sub_comm d v]

/-- Positive wirings have to avoid equal sums. -/
def Clear {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  Function.Injective (fun i : Fin n => i.val + (p i).val)

theorem identity_clear (n : ℕ) : Clear (Equiv.refl (Fin n)) := by
  intro i j h
  simp only [Equiv.refl_apply] at h
  exact Fin.ext (by omega)

theorem last_swap {n : ℕ} (i j : Fin n) (h : i ≠ j) : ¬Clear (Equiv.swap i j) := by
  intro hc
  apply h
  apply hc
  simp [add_comm]

theorem previous_swap {n : ℕ} (p : Equiv.Perm (Fin n)) (hp : Clear p)
    (i j : Fin n) (h : i ≠ j) (hz : ∀ l, p (Equiv.swap i j l) = l) : False := by
  apply h
  apply hp
  have hi := hz i
  have hj := hz j
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hi hj
  simp [hi, hj, add_comm]

theorem sign_cost (a b : ℝ) (ha : 3 ≤ a) (hb : 1 ≤ b) :
    6 ≤ (a+b)^2/2 - (a-b)^2/2 := by nlinarith

theorem detour_length (f g u : ℕ) (hp : 1 ≤ f) (h : f = g) (hu : 2 ≤ u) :
    4 ≤ f+g+u := by omega

/-- Column magnitudes use 1-based indices. Signed bundles keep the labels
    of the positive and negative bands separate. -/
def code (i v : ℤ) : Bool × ℤ := (decide (0 < v), i+v)

def triple (i a b c : ℤ) : Prop :=
  code i a ≠ code (i+1) b ∧ code i a ≠ code (i+2) c ∧ code (i+1) b ≠ code (i+2) c

theorem viable_path (i : ℤ) (hi : 0 < i) :
    triple i (i+1) (i+2) i ∧ triple i (i+1) (i+2) (-i) ∧
    triple i (i+1) (-i) (i+2) ∧ triple i (-i) (i+1) (i+2) ∧
    triple i i (i+1) (i+2) := by
  simp only [triple, code, Ne, Prod.mk.injEq, decide_eq_decide]
  omega

theorem separated_blocks (i j a b r : ℤ) (hi : i < r) (ha : a < r)
    (hj : r ≤ j) (hb : r ≤ b) : i+a < j+b := by omega

theorem fourth_power (q a b c d : ℝ) :
    (q*a)*(q*b)*(q*c)*(q*d) = q^4*(a*b*c*d) := by ring

theorem tag_gap (d x y : ℝ) (hd : 0 < d) (hx : 8 ≤ x*d) (hy : y*d ≤ 9/100) :
    y < x := by
  apply lt_of_mul_lt_mul_right _ hd.le
  linarith

theorem two_moves (q a : ℝ) :
    (q*a)*q + (q*a)*q + (q*a)*q = 3*a*q^2 := by ring

theorem advantage (q a : ℝ) (hq : 0 < q) (ha : 0 < a)
    (b c d e : ℝ) (h : b ≤ 1) (i : c ≤ 1) (j : d ≤ 1) (k : e ≤ 1) :
    (a*q^4*(b+c+d+e))*(3/(4*q^2)) ≤ 3*a*q^2 := by
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hu := mul_le_mul_of_nonneg_left (show b+c+d+e ≤ 4 by linarith)
    (show 0 ≤ a*q^4 by positivity)
  linarith

theorem paid_subset (q w a b c μ : ℝ) :
    (w*q)*(a*q)*(b*(1-μ))*(b*(1-μ)) +
    (w*q)*(c*q)*(b*(1-μ))*(b*(1-μ)) =
    w*q^2*(a+c)*(b*(1-μ))^2 := by ring

theorem ratio_orders (q A B : ℝ) (hq : 0 < q) (ha : 0 < A) :
    (q^2*B)/(q^4*A) = (B/A)/q^2 := by
  field_simp

end RayDetour
