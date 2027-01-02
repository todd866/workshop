import Mathlib

namespace RayTick

theorem sum_fixed (a b c d x : ℝ) :
    (a+x)+(b+x)+(c-x)+(d-x)=a+b+c+d := by ring

theorem doubled (a p : ℝ) : 2*(a+p)-2*a=2*p := by ring

theorem guard {v p : ℝ} (hv : 0 < v) (hu : v ≤ 66) (hp : 3 ≤ p) :
    940 < 11000*(2*p)/v := by
  rw [lt_div_iff₀ hv]
  linarith

theorem separate {x y : ℝ} (hx : 1 ≤ x) (hy : y ≤ 11/5) :
    11000*y/(3000000*x) < 1/120 := by
  rw [div_lt_iff₀ (by linarith : 0 < 3000000*x)]
  linarith

theorem not_twice {a b r n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : a < 1/120) (hv : b < 1/120)
    (hr : 1/120 < |r-n|) (h : r-n = a-b) : False := by
  rw [h] at hr
  exact (not_lt.mpr (abs_le.mpr (by constructor <;> linarith))) hr

theorem slot (f : Fin 5 → Fin 4) : ∃ i j, i ≠ j ∧ f i = f j := by
  by_contra! h
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hn
    exact h i j hn he
  have := Fintype.card_le_of_injective f hinj
  simp at this

theorem preserve {c l r a : ℝ} (h : 2*c=a*(l+r)) :
    a*((l+r)/2)=c := by linarith

theorem drift_bound {b e : ℝ} (hb : b ≤ 65/1000000)
    (he : |e| ≤ 6*b+1/10000) : |e| ≤ 49/100000 := by linarith

theorem iterate (m s b : ℝ) (hs : 0 < s) :
    ((1-m+s)*b+s)/(1+s)=(1-m/(1+s))*b+s/(1+s) := by
  have h : 1+s ≠ 0 := by linarith
  field_simp
  ring

theorem gain {d e : ℝ} (hd : 1/960 ≤ d) (he : |e| ≤ 49/100000) :
    3/100000000 < 13*(d+e)/200000 := by linarith [(abs_le.mp he).1]

theorem loss {d e : ℝ} (hd : d ≤ -1/256) (he : |e| ≤ 49/100000) :
    13*(d+e)/1600000 < -2/100000000 := by linarith [(abs_le.mp he).2]

end RayTick
