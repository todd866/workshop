import Mathlib

/-! Algebra and margins used in CLOCK_RAY_GERM.md.
The differential equations, Fourier argument and population law are in the note. -/
namespace RayGerm
noncomputable section
open Real Finset

variable {I : Type*} [Fintype I]

def signal (H : I → I → ℝ) (p q u v : I → ℝ) (i : I) : ℝ :=
  u i - v i - ∑ j, H i j * (p j - q j)

def memory (p q u v : I → ℝ) (i : I) : ℝ := p i + q i - u i - v i

theorem independent_write (H : I → I → ℝ) (p q u v a : I → ℝ) (i : I) :
    signal H (fun j => p j+a j/4) (fun j => q j+a j/4)
      (fun j => u j-a j/4) (fun j => v j-a j/4) i = signal H p q u v i ∧
    memory (fun j => p j+a j/4) (fun j => q j+a j/4)
      (fun j => u j-a j/4) (fun j => v j-a j/4) i = memory p q u v i + a i := by
  constructor
  · simp only [signal, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]
  · unfold memory; ring

theorem pulse_neutral (p q u v a b : ℝ) :
    (p+a/2)+(q-a/2)-(u+b/2)-(v-b/2) = p+q-u-v := by ring

theorem no_backreaction (p q u v a b : ℝ) :
    (p-a)+(q+a)-(u+b)-(v-b)=p+q-u-v := by ring

theorem joint_coordinates (H : I → I → ℝ) (z m x v : I → ℝ) (i : I) :
    let y := fun l => z l + ∑ j, H l j * x j
    let q := fun l => v l + (m l - x l + y l)/2
    let p := fun l => q l + x l
    let u := fun l => v l + y l
    signal H p q u v i = z i ∧ memory p q u v i = m i ∧ p i - q i = x i := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [signal, add_sub_cancel_left]
    ring
  · unfold memory
    ring
  · exact add_sub_cancel_left _ _

theorem physical_write (m b b' e : ℝ) (h : m = b * π/2 + e) :
    m + (b'-b)*π/2 = b'*π/2 + e := by rw [h]; ring

theorem rotation_invariant (p q u v t : ℝ) :
    (p+t)+(q+t)-(u+t)-(v+t) = p+q-u-v := by ring

theorem contact (p q u v e : ℝ) (hp : |p| ≤ 1/32+1/1000)
    (hq : |q| ≤ 1/32+1/1000) (hu : |u| ≤ 1/32+1/1000)
    (hv : |v| ≤ 1/32+1/1000) (he : |e| ≤ 3/100) :
    |e+p+q-u-v| < 1/5 := by
  rw [abs_le] at hp hq hu hv he
  rw [abs_lt]
  constructor <;> linarith

theorem contact_angle : (1:ℝ)/32 < sin (1/32+1/1000) := by
  linarith [Real.sin_ge_sub_cube (show 0 ≤ (1:ℝ)/32+1/1000 by norm_num)]

theorem contraction_angle (e a : ℝ) (he : |e| ≤ 226/1000) (ha : |a| ≤ 26/1000) :
    4/5 ≤ cos (2*e+4*a) := by
  have h : |2*e+4*a| ≤ 3/5 := by
    rw [abs_le] at *
    constructor <;> linarith
  have hh := sq_le_sq.mpr (h.trans (le_abs_self _))
  nlinarith [@Real.one_sub_sq_div_two_le_cos (2*e+4*a)]

theorem price (before after sent : ℝ)
    (h : (3:ℝ)/5 < before) (hs : after < 1/500)
    (pos : 0 < sent) :
    let cov := sent*after - before*sent
    43/80 < before-1/16 ∧ cov/sent < -299/500 ∧
      after-1/16 = (before-1/16) + cov/sent := by
  have id : (sent*after - before*sent)/sent = after-before := by
    field_simp
  dsimp only
  rw [id]
  constructor
  · linarith
  · constructor <;> linarith

theorem upkeep (W : ℝ) (h : 869152059/12800 ≤ W) :
    67584 < (255/256)*W := by linarith

theorem worst_visible (a : ℝ) (ha : |a| ≤ 1/5) :
    |a| < π/4 := by linarith [Real.pi_gt_three]

theorem signal_visibility (s t both : ℕ)
    (hs : s = 4) (ht : t = 4) :
    12 ≤ 3*both + 2*(s-both) + 2*(t-both) := by omega

theorem low_founder (sent bad : ℝ) (s : 1/40 < sent) (b : bad < 1/20000) :
    499/20000 < sent-bad := by linarith

theorem lineage (p : ℕ → ℝ) (e : ℝ) (start : p 0 = 1)
    (step : ∀ n, p n - e ≤ p (n+1)) (n : ℕ) :
    1 - (n:ℝ)*e ≤ p n := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    push_cast
    linarith [step n]

theorem clock_margin : (52/1000:ℝ) + 34*(1/32+1/1000) < 135/100 := by norm_num

theorem joint_count : (2:ℕ)^16 * 4^16 = 2^48 := by decide

theorem depth : (1:ℝ) - 1000000000*(1/10^12) = 999/1000 := by norm_num

theorem two_per_index (x y z : ℝ) (hn : x ≠ 0 ∨ y ≠ 0) :
    ((z-x ≠ 0 ∧ z+x ≠ 0) ∨ (y-z ≠ 0 ∧ -y-z ≠ 0) ∨
      ((z-x ≠ 0 ∨ z+x ≠ 0) ∧ (y-z ≠ 0 ∨ -y-z ≠ 0))) := by
  by_contra! h
  rcases hn with h1|h1 <;> apply h1 <;> grind

theorem ratio_four (x y z : ℝ) (hx : x ≠ 0) (h : |y| = 4*|x|) :
    ((z-y ≠ 0 ∧ z+y ≠ 0) ∧ (x-z ≠ 0 ∨ -x-z ≠ 0)) ∨
    ((z-y ≠ 0 ∨ z+y ≠ 0) ∧ (x-z ≠ 0 ∧ -x-z ≠ 0)) := by
  rcases le_total 0 x with a|a <;> rcases le_total 0 y with b|b <;>
    simp only [abs_of_nonneg, abs_of_nonpos, a, b] at h <;> grind

end
end RayGerm
