import Mathlib

/- Scalar algebra for CLOCK_RAY_BRAID.md. Motion, outgoing conditions and
   convergence are written arguments. -/
namespace RayBraid
noncomputable section

def terminal (S : ℝ) : ℝ := (9-S^2)/8

theorem initial (s : ℝ) (h : s^2 = 1) : terminal s = 1 := by
  unfold terminal
  linarith

theorem channel (a b : ℝ) : (a+b)*(a-b) = a^2-b^2 := by ring

theorem disturbance (v b : ℝ) :
    -v^2 + 2*b*v = b^2 - (v-b)^2 ∧ -v^2 + 2*b*v ≤ b^2 := by
  constructor
  · ring
  · nlinarith [sq_nonneg (v-b)]

theorem reserve (e w a : ℝ) (h : e+w < 1) (ha : 0 ≤ a) : e+w-a < 1 := by
  linarith

theorem reversed (a b : ℝ) :
    -b + -a = -(a+b) ∧ -b - -a = a-b := by constructor <;> ring

theorem energyRate (v w f : ℝ) :
    v*(-(f+w))+v*f = -v*w := by ring

theorem energySum {ι : Type} (I : Finset ι) (v f : ι → ℝ) :
    (∑ i ∈ I, (v i*(-(f i+v i))+v i*f i)) = -(∑ i ∈ I, (v i)^2) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem slider (a b c x : ℝ) :
    3/8*((x-a)^2+(1-a^2)+(x-b)^2+(1-b^2)+(x-c)^2+(1-c^2)) =
    terminal (a+b+c) + 9/8*(x-(a+b+c)/3)^2 := by
  unfold terminal
  ring

theorem minimizer (a b c x : ℝ) :
    terminal (a+b+c) + 9/8*(x-(a+b+c)/3)^2 = terminal (a+b+c) ↔
    x = (a+b+c)/3 := by
  constructor
  · intro h
    nlinarith [sq_nonneg (x-(a+b+c)/3)]
  · intro h
    rw [h]
    ring

theorem pairwise (a b c : ℝ) :
    terminal (a+b+c) =
    ((1-a^2)+(1-b^2)+(1-c^2)+2*((1-a*b)+(1-b*c)+(1-a*c)))/8 := by
  unfold terminal
  ring

theorem below (S K F : ℝ) (hk : 0 ≤ K) (hf : 0 ≤ F)
    (h : K+F+terminal S < 1) : 1 < S^2 := by
  unfold terminal at h
  linarith

theorem excludesZero (S : ℝ) (h : 1 < S^2) : S ≠ 0 := by
  intro e
  rw [e] at h
  norm_num at h

theorem linkMin (c s : ℝ) (h : c^2+s^2 = 1) (hs : s = 0)
    (he : 1-c < 1) : c = 1 := by
  rw [hs] at h
  nlinarith

theorem endSign (c s S : ℝ) (h : c^2+s^2 = 1) (hk : 1 < S^2)
    (hf : S*s/4 = 0) : c = 1 ∨ c = -1 := by
  have hh : S*s = 0 := by linarith
  have e := (mul_eq_zero.mp hh).resolve_left (excludesZero S hk)
  rw [e] at h
  have : (c-1)*(c+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with g|g
  · left; linarith
  · right; linarith

theorem unanimity (a b c : ℝ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (he : 1 < (a+b+c)^2) : a = b ∧ b = c := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> norm_num at *

theorem anonymous (a b c : ℝ) :
    terminal (a+b+c) = terminal (b+c+a) ∧
    terminal (a+b+c) = terminal (-a-b-c) := by
  unfold terminal
  constructor <;> ring

theorem readout (n : ℕ) (p t : ℕ → ℝ) (h : p 0 = 0) :
    ∑ j ∈ Finset.range n, (p (j+1)-p j-t j) =
      p n - ∑ j ∈ Finset.range n, t j := by
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub, h, sub_zero]

theorem signedMode (n : ℕ) (t : ℕ → ℝ)
    (h : ∑ i ∈ Finset.range n, t i = 0) :
    let p := fun j => ∑ i ∈ Finset.range j, t i
    p n = 0 ∧ ∀ j, p (j+1)-p j-t j = 0 := by
  refine ⟨h, ?_⟩
  intro j
  simp [Finset.sum_range_succ]

theorem seedForce (S : ℝ) (h : S^2 = 1) : S*(1:ℝ)/4 ≠ 0 := by
  intro e
  have : S = 0 := by linarith
  rw [this] at h
  norm_num at h

theorem manyModes (n : ℕ) (h : 1 ≤ n) :
    6*n = 3*(n+1)+3*(n-1) := by omega

end
end RayBraid
