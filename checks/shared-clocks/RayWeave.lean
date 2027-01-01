import Mathlib

/- Finite differences, the frequency test and energy estimates.
   The flow, relaxation and phase averaging arguments are in CLOCK_RAY_WEAVE.md. -/
namespace RayWeave
open Finset

section
variable {G : Type*} [AddCommGroup G]

def step (x : ℕ → G) (i : ℕ) : G := x (i+1) - x i

def integrate (c : G) (y : ℕ → G) (i : ℕ) : G := c + ∑ j ∈ range i, y j

theorem inverse (c : G) (y : ℕ → G) : step (integrate c y) = y := by
  funext i
  simp [step, integrate, sum_range_succ, ← add_assoc]

theorem recover (x : ℕ → G) : integrate (x 0) (step x) = x := by
  funext i
  induction i with
  | zero => simp [integrate]
  | succ i ih =>
    unfold integrate at *
    rw [sum_range_succ, ← add_assoc, ih]
    simp [step]

def window : ℕ → (ℕ → G) → ℕ → G
  | 0, x => x
  | d+1, x => window d (step x)

def assemble : ℕ → (ℕ → G) → (ℕ → G) → ℕ → G
  | 0, _, y => y
  | d+1, c, y => integrate (c 0) (assemble d (fun i => c (i+1)) y)

theorem arbitrary (d : ℕ) (c y : ℕ → G) : window d (assemble d c y) = y := by
  induction d generalizing c with
  | zero => rfl
  | succ d ih => rw [assemble, window, inverse, ih]

theorem locality (d : ℕ) (i : ℕ) {x y : ℕ → G}
    (h : ∀ j, i ≤ j → j ≤ i+d → x j = y j) : window d x i = window d y i := by
  induction d generalizing x y with
  | zero => exact h i le_rfl le_rfl
  | succ d ih =>
    rw [window, window]
    apply ih
    intro j hj hk
    unfold step
    rw [h (j+1) (by omega) (by omega), h j hj (by omega)]

theorem sameSpeed (d : ℕ) (c : G) : window (d+1) (fun _ => c) = 0 := by
  induction d generalizing c with
  | zero => funext i; simp [window, step]
  | succ d ih =>
    rw [window]
    rw [show step (fun _ => c) = fun _ => 0 by funext i; simp [step]]
    exact ih 0
end

theorem noResonance {d : ℕ} (s : Fin d → ℚ) (hs : Function.Injective s)
    (b : Fin d → ℝ)
    (hb : ∀ q : Fin d → ℚ, (∑ i, (q i : ℝ) * b i) = 0 → q = 0)
    (m : Fin d → ℚ)
    (h : (∑ j, (m j : ℝ) * ∑ i : Fin d, (s j : ℝ)^i.val * b i) = 0) :
    m = 0 := by
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hs
  have hz : (fun i : Fin d => ∑ j, m j * s j ^ i.val) = 0 := by
    apply hb
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, sum_mul]
    rw [sum_comm]
    simp only [mul_sum, mul_assoc] at h ⊢
    exact h
  exact fun i => congrFun hz i

noncomputable def solo (x v : ℝ) := v^2/2 + (1-x^2)/8
noncomputable def push (c x y : ℝ) := c*(x+y)/4

theorem split (x y : ℝ) : 1/2 - (x+y)^2/8 =
    solo x 0 + solo y 0 + (1-x*y)/4 := by unfold solo; ring

theorem loss (x y c e v w : ℝ) :
    v*(push c x y-2*v) + w*(push e y x-2*w) -
      (x+y)*(c*v+e*w)/4 = -2*(v^2+w^2) := by unfold push; ring

theorem upper {c x y : ℝ} (hc : 0 ≤ c) (h : c ≤ 1)
    (hx : x ≤ 1) (hy : y ≤ 1) : push c x y ≤ c/2 ∧ push c x y ≤ 1/2 := by
  have hb : push c x y ≤ c/2 := by
    unfold push
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hx hy) hc]
  exact ⟨hb, by linarith⟩

theorem forward {c x y : ℝ} (hc : 2/3 ≤ c) (hx : 0 ≤ x) (hy : 1/2 ≤ y) :
    1/12 ≤ push c x y := by
  unfold push
  nlinarith [mul_nonneg (show 0 ≤ c - 2/3 by linarith) (show 0 ≤ x+y by linarith)]

theorem crossing {angle exponential : ℝ} (he : 0 ≤ exponential)
    (ha : (20 - (1-exponential)/2)/24 ≤ angle) : Real.pi/4 < angle := by
  linarith [Real.pi_lt_d2]

theorem release {x v : ℝ} (hx : 1/2 ≤ x^2) (hv : |v| ≤ 1/4) :
    solo x v ≤ 3/32 := by
  unfold solo
  rw [abs_le] at hv
  nlinarith [hv.1, hv.2]

theorem burst (x c v b : ℝ) :
    v*(c*x/4-2*v+4*b) - x*c*v/4 = 2*b^2 - 2*(v-b)^2 := by ring

theorem protectedSign {x v e : ℝ} (he : e < 1/32)
    (h : solo x v ≤ 3/32 + e) : x ≠ 0 := by
  intro hz
  unfold solo at h
  nlinarith [sq_nonneg v]

theorem across {ι : Type*} [Fintype ι] (cost x v : ι → ℝ)
    (hc : ∀ i, 0 ≤ cost i) (ht : ∑ i, cost i < 1/32)
    (hs : ∀ i, solo (x i) (v i) ≤ 3/32 + cost i) :
    ∀ i, x i ≠ 0 := by
  intro i
  exact protectedSign (lt_of_le_of_lt (single_le_sum (fun j _ => hc j) (mem_univ i)) ht)
    (hs i)

theorem bound (d : ℕ) (e : ℕ → ℝ) (r : ℝ) (h : ∀ i, |e i| ≤ r) :
    ∀ i, |window d e i| ≤ 2^d * r := by
  induction d generalizing e r with
  | zero => simpa [window]
  | succ d ih =>
    have he : ∀ i, |step e i| ≤ 2*r := by
      intro i
      exact (abs_sub _ _).trans (by linarith [h (i+1), h i])
    intro i
    rw [window, pow_succ, mul_assoc]
    exact ih _ _ he i

theorem alternating (d : ℕ) (r : ℝ) (i : ℕ) :
    window d (fun j => (-1:ℝ)^j*r) i = (-1:ℝ)^i*((-2)^d*r) := by
  induction d generalizing r with
  | zero => simp [window]
  | succ d ih =>
    have h : step (fun j => (-1:ℝ)^j*r) = (fun j => (-1:ℝ)^j*(-2*r)) := by
      funext j
      simp only [step, pow_succ]
      ring
    rw [window, h, ih, pow_succ]
    ring

theorem admissible {d : ℕ} {r : ℝ} (e : ℕ → ℝ)
    (h : ∀ i, |e i| ≤ r) (hh : 2^d*r < Real.pi/2) (i : ℕ) :
    |window d e i| < Real.pi/2 := (bound d e r h i).trans_lt hh

end RayWeave
