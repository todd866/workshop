import Mathlib

/- Algebra for CLOCK_RAY_PASS.md. The collision itinerary, arc averages,
   independent sampling and population law are justified or specified there. -/
namespace RayPass
noncomputable section

def q (a b c : ℝ) := a - 2*b + c

theorem exchange (a b c x y z : ℝ) :
    let k := (q a b c - q x y z)/6
    q (a-k) (b+2*k) (c-k) = q x y z ∧ q (x+k) (y-2*k) (z+k) = q a b c ∧
    (a-k)^2+(b+2*k)^2+(c-k)^2+(x+k)^2+(y-2*k)^2+(z+k)^2 =
      a^2+b^2+c^2+x^2+y^2+z^2 := by
  simp only [q]
  constructor
  · ring
  constructor <;> ring

theorem tangent (a b c k : ℝ) :
    a-k+(b+2*k)+(c-k) = a+b+c ∧ (c-k)-(a-k) = c-a := by
  constructor <;> ring

theorem reflected (a b c : ℝ) :
    let u := q a b c
    q (a-u/3) (b+2*u/3) (c-u/3) = -u ∧
    (a-u/3)^2+(b+2*u/3)^2+(c-u/3)^2 = a^2+b^2+c^2 ∧
    ((a-u/3)+u/6, (b+2*u/3)-2*u/6, (c-u/3)+u/6) =
      (a-u/6, b+2*u/6, c-u/6) := by
  simp only [q, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

-- Slots are donor, first arrival, blank, second arrival.
def route (p u s v : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let hit := fun (a b : ℝ) => (b,a)
  let r := hit p u
  let t := hit r.1 s
  let w := hit t.1 v
  (w.1, r.2, t.2, w.2)

theorem forward (u v : ℝ) : route 0 u 0 v = (v,0,u,0) := rfl

theorem backwards (p u s v : ℝ) :
    let r := route p u s v
    (r.2.1,r.2.2.1,r.2.2.2,r.1) = (p,u,s,v) := rfl

theorem through (x g u : ℝ) (hu : u ≠ 0) : x+u*(g/u) = x+g := by field_simp

theorem oneBlankShort (u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (a b c : ℝ) (h : [a,b,c].Perm [0,u,v]) : ¬ (b=0 ∧ c=0) := by
  rintro ⟨rfl,rfl⟩
  have j := h.count_eq (a := (0 : ℝ))
  simp [List.count_cons, hu, hv] at j
  split at j <;> omega

theorem debit (u v : ℝ) (h : u^2/12 ≤ 1/10944) (j : v^2/12 ≤ 1/10944) :
    (u^2+v^2)/12 ≤ 1/5472 := by linarith

theorem arc {c s : ℝ} (hs : 0 ≤ s) (h : 3*s ≤ 2+c) :
    3*s^2-2*s ≤ s*c := by nlinarith [mul_le_mul_of_nonneg_left h hs]

theorem variance {m t : ℝ} (h : 3*m^2-2*m ≤ t) :
    (1-m)^2/2 ≤ (1+t)/2-m^2 := by linarith

def gain : ℝ := 40128/(2*41943040)
def floorFactor : ℝ := 1-(44/7/2048)^2/12
def lower (m : ℝ) := floorFactor * (m*(1+gain*(1-m)^2))

theorem selected {m v c f y : ℝ} (hm : 0 ≤ m) (hv : (1-m)^2/2 ≤ v)
    (hc : 40128*m*v ≤ c) (hf : 0 < f) (hf' : f ≤ 41943040)
    (hy : y = m + c/f) :
    m*(1+gain*(1-m)^2) ≤ y := by
  rw [hy, add_comm m, ← sub_le_iff_le_add, le_div_iff₀ hf]
  unfold gain
  have h := mul_le_mul_of_nonneg_left hf' (show 0 ≤ m*(1-m)^2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hv hm]

theorem retained {m y r : ℝ} (hm : 0 ≤ m) (hr : floorFactor ≤ r)
    (hy : m*(1+gain*(1-m)^2) ≤ y) : lower m ≤ r*y := by
  have hf : 0 ≤ floorFactor := by unfold floorFactor; norm_num
  have hg : 0 ≤ gain := by unfold gain; norm_num
  exact mul_le_mul hr hy (by positivity) (hf.trans hr)

theorem growth {m : ℝ} (hm : 0 ≤ m) (hb : m ≤ 19/20) :
    (1+1/3000000)*m ≤ lower m := by
  have h : 1/400 ≤ (1-m)^2 := by nlinarith [sq_nonneg (m-19/20)]
  unfold lower floorFactor gain
  nlinarith [mul_le_mul_of_nonneg_left h hm]

theorem permanent {m : ℝ} (hb : 19/20 ≤ m) : 19/20 ≤ lower m := by
  have h : 0 ≤ (m-19/20)*(1-m)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have j : 0 ≤ (m-19/20)^2 := sq_nonneg _
  unfold lower floorFactor gain
  nlinarith

theorem advantage {m : ℝ} (hm : 19/20 ≤ m) :
    (1:ℝ)/15000 < 1/4500 - (1-m^2)/640 := by
  nlinarith [sq_nonneg (m-19/20)]

theorem coarse {m y : ℝ} (hm : 0 ≤ m)
    (hy : y ≤ m + (32*4096+4*784)*m/(5*4096^2*(34/100))) :
    y/2 ≤ 503/1000*m := by
  norm_num at hy
  linarith

theorem pairFloor {w : ℝ}
    (hw : 919359/2621440 - 29406492809689/27624826994688000 -
      1/5472 - 2/640 ≤ w) : 34/100 < w := by linarith

theorem slope {a b m t z w : ℝ} (ha : 43264 ≤ a) (hb : 0 ≤ b)
    (hb' : b ≤ 784) (hm : 0 ≤ m) (ht : |t| ≤ m)
    (hz : |z| ≤ 1) (hw : |w| ≤ 1) :
    40128*m ≤ a*m - 2*b*t*(z+w) := by
  have ad : |z+w| ≤ 2 := (abs_add_le z w).trans (by linarith)
  have bd : t*(z+w) ≤ m*2 :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ht ad (abs_nonneg _) hm)
  nlinarith [mul_le_mul_of_nonneg_right ha hm, mul_le_mul_of_nonneg_left bd hb,
    mul_le_mul_of_nonneg_right hb' hm]

theorem noise {h r : ℝ} (hh : 0 < h) (hu : h ≤ 44/7/2048)
    (hs : h - h^3/6 ≤ Real.sin h) (hr : r = (1+Real.sin h/h)/2) :
    floorFactor ≤ r := by
  have hs' : 1-h^2/6 ≤ Real.sin h / h := by
    rw [le_div_iff₀ hh]
    linarith
  unfold floorFactor
  nlinarith

end
end RayPass
