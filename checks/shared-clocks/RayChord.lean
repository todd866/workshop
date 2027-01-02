import Mathlib

namespace RayChord

def row (a b c d : ℝ) := a+b-c-d

theorem retained (a b c d x : ℝ) :
    row (a-x) (b-x) (c+x) (d+x) = row a b c d - 4*x := by
  unfold row
  ring

theorem transverse (a b c d x : ℝ) :
    row (a-x) (c+x) (b-x) (d+x) = row a c b d ∧
    row (a-x) (d+x) (b-x) (c+x) = row a d b c := by
  unfold row
  constructor <;> ring

theorem untuned {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    {T w : ℝ} (hw : 8 ≤ |w| * T) (ht : 0 < T) :
    |(a-b)/(w*T)| ≤ 1/4 := by
  rw [abs_div, abs_mul, abs_of_pos ht, div_le_iff₀ (by linarith : 0 < |w| * T)]
  linarith [abs_sub a b]

theorem quiet {a e : ℝ} (ha : |a| ≤ 1/4) (he : |e| ≤ 1/8) :
    |a+e| < 1/2 := by linarith [abs_add_le a e]

theorem identifies {a e : ℝ} (ha : 3/4 ≤ a) (he : |e| ≤ 1/8) :
    1/2 < a+e := by linarith [(abs_le.mp he).1]

theorem restoring {d k s : ℝ} (hk : 0 < k) (hd : |d| ≤ k/4) (hs : 1/2 ≤ s) :
    d-k*s ≤ -k/4 ∧ k/4 ≤ d+k*s := by
  have h := mul_le_mul_of_nonneg_left hs hk.le
  constructor <;> linarith [(abs_le.mp hd).1, (abs_le.mp hd).2]

theorem capture {d k s : ℝ} (hk : 0 < k) (hd : |d| ≤ k/4) (hs : s = d/k) :
    d-k*s = 0 ∧ |s| ≤ 1/4 := by
  subst s
  rw [mul_div_cancel₀ _ hk.ne', abs_div, abs_of_pos hk]
  exact ⟨sub_self _, (div_le_iff₀ hk).mpr (by linarith)⟩

end RayChord
