import Mathlib
namespace ClockBalance


theorem schedule (k a b : ℝ) :
    let z := (-k-a-b)/2
    let y := (a+43*k-74*z)/40
    let x := -k-y-z
    k+x+y+z=0 ∧ -k-x-y-z=0 ∧
      a-43*x-83*y-117*z=0 ∧ b+42*x+82*y+118*z=0 := by
  dsimp
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem single_order (a b x y z : ℝ) (hk : x+y+z=0)
    (ha : a-43*x-83*y-123*z=0) (hb : b+42*x+82*y+122*z=0) :
    a+b=0 := by linarith

theorem return_reading (T kick moment : ℝ) (h : kick=0) (g : moment=0) :
    T*kick-moment=0 := by rw [h,g]; ring

theorem cost (j norm : ℝ) (h : 0 < norm) :
    -(-j/norm)*norm=j := by field_simp

theorem centered {ι : Type} (s : Finset ι) (x f : ι → ℝ) (T : ℝ)
    (h : ∑ i ∈ s, x i * f i = 0) :
    ∑ i ∈ s, (T+x i)*f i = T * ∑ i ∈ s, f i := by
  simp_rw [add_mul, Finset.sum_add_distrib, h, add_zero, Finset.mul_sum]

theorem paired {ι : Type} (s : Finset ι) (f : ι → ℝ) (r : ι → ι)
    (hr : ∀ i ∈ s, r i ∈ s) (hi : ∀ i ∈ s, r (r i) = i)
    (hf : ∀ i ∈ s, f (r i) = - f i) : ∑ i ∈ s, f i = 0 := by
  have e : ∑ i ∈ s, f i = ∑ i ∈ s, -f i := by
    apply Finset.sum_bij (fun i _ => r i)
    · exact hr
    · intro i h j k eq
      rw [← hi i h, ← hi j k, eq]
    · exact fun j h => ⟨r j, hr j h, hi j h⟩
    · intro i h
      simp [hf i h]
  rw [Finset.sum_neg_distrib] at e
  linarith
end ClockBalance
