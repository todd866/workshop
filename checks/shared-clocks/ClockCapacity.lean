import Mathlib
namespace ClockCapacity

-- F measured in outer rungs, with tolerance eta on each sample.
theorem repeat_span (a b c d j k η μ h N l : ℝ)
    (ha : |a-j| ≤ η) (hb : |b-(j+k)| ≤ η)
    (hc : |c-d| ≤ η) (hd : |l-(d+k)| ≤ η)
    (growth : μ*h/N ≤ (l-c)-(b-a)) (hN : 0 < N) :
    μ*h ≤ 4*η*N := by
  apply (div_le_iff₀ hN).mp
  rw [abs_le] at ha hb hc hd
  linarith

theorem sum_step (L h N η μ : ℝ) (hm : 0 < μ) (hh : 0 < h) :
    L*h*(1+4*η*N/(μ*h)) = L*h+4*L*η*N/μ := by
  field_simp

theorem outside (w δ a : ℝ) (hw : 0 ≤ w) (hd : 0 ≤ δ) (ha : δ ≤ |a|) :
    w*δ^2 ≤ w*a^2 := by
  apply mul_le_mul_of_nonneg_left _ hw
  nlinarith [sq_abs a]

theorem success (good bad : ℝ) :
    (good+bad)^2 ≤ 2*good^2+2*bad^2 := by
  nlinarith [sq_nonneg (good-bad)]

-- Scaled variables. Step d, half-count m, total width 2*m*d.
theorem phase (m d k a : ℝ) (hd : 0 < d) (hk : 0 < k) :
    a*(m*d)^2/(k*d)=a*m^2*d/k := by
  field_simp

theorem tangent_loss (z R δ : ℝ) (h : 0 < R) :
    R/2*(1-(z+δ/R)^2)-R/2*(1-z^2) =
    -z*δ-δ^2/(2*R) := by
  field_simp
  ring

end ClockCapacity
