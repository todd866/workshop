import Mathlib

/-! RayChime. Angles in the detector are measured in turns. The last
recovery estimates use radians. See CLOCK_RAY_CHIME.md for the mechanics. -/
namespace RayChime

def Tracks (s : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ 15 → j ≤ 15 →
    |(x j - x i) - ((j : ℝ)-i)*s| ≤ 5/21*s

def Home (x : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ 15 → j ≤ 15 →
    ∃ m : ℤ, |(x j - x i) - m| ≤ 249/1000

def Away (x : ℕ → ℝ) : Prop :=
  ∃ i j : ℕ, i ≤ 15 ∧ j ≤ 15 ∧
    ∀ m : ℤ, 1/3 - 1/200 ≤ |(x j - x i) - m|

theorem tracking_envelope (s c : ℝ) (x : ℕ → ℝ)
    (h : ∀ i : ℕ, i ≤ 15 → |x i - (c + i*s)| ≤ 5/42*s) : Tracks s x := by
  intro i j hi hj
  have u := h i hi
  have v := h j hj
  rw [abs_le] at u v ⊢
  constructor <;> linarith

-- The controller does not need the sorted order used in this proof.
theorem adjacent {s : ℝ} {x : ℕ → ℝ} (hs : s ≤ 1) (ht : Tracks s x)
    {i : ℕ} (hi : i < 15) {n : ℤ}
    (hn : |(x (i+1)-x i)-n| ≤ 249/1000) : |(n : ℝ)-s| < 1/2 := by
  have h := ht i (i+1) (by omega) (by omega)
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_mul] at h
  rw [abs_le] at h hn
  rw [abs_lt]
  constructor <;> linarith

theorem same_integer {m n : ℤ} (h : |(m:ℝ)-n| < 1) : m = n := by
  rw [abs_lt] at h
  have a : (-1:ℤ) < m-n := by exact_mod_cast h.1
  have b : m-n < (1:ℤ) := by exact_mod_cast h.2
  omega

theorem join_steps {u v : ℝ} {a b c : ℤ} (hu : |u-a| ≤ 249/1000)
    (hv : |v-b| ≤ 249/1000) (hw : |u+v-c| ≤ 249/1000) : a+b = c := by
  apply same_integer
  rw [Int.cast_add, abs_lt]
  rw [abs_le] at hu hv hw
  constructor <;> linarith

theorem winding {s : ℝ} {x : ℕ → ℝ} (hs : s ≤ 1) (ht : Tracks s x)
    (hh : Home x) {n : ℤ} (hn : |(n:ℝ)-s| < 1/2)
    (i : ℕ) (hi : i ≤ 15) : |x i-x 0-((i:ℤ)*n:ℤ)| ≤ 249/1000 := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    obtain ⟨b,hb⟩ := hh i (i+1) (by omega) hi
    have ha := adjacent hs ht (by omega : i < 15) hb
    have eq : b = n := by
      apply same_integer
      rw [abs_lt] at ha hn ⊢
      constructor <;> linarith
    subst b
    obtain ⟨c,hc⟩ := hh 0 (i+1) (by decide) hi
    have he := join_steps (ih (by omega)) hb (c := c) (by
      rw [show x i-x 0+(x (i+1)-x i) = x (i+1)-x 0 by ring]
      exact hc)
    rw [Nat.cast_succ, add_mul, one_mul, he]
    exact hc

theorem departure {s : ℝ} {x : ℕ → ℝ} (hs : 0 ≤ s)
    (ht : Tracks s x) (hf : Away x) : 1/50 < s := by
  obtain ⟨i,j,hi,hj,h⟩ := hf
  have hh := ht i j hi hj
  have h0 := h 0
  rw [Int.cast_zero, sub_zero, le_abs] at h0
  rw [abs_le] at hh
  have ai : (i:ℝ) ≤ 15 := by exact_mod_cast hi
  have aj : (j:ℝ) ≤ 15 := by exact_mod_cast hj
  have p := mul_le_mul_of_nonneg_right ai hs
  have q := mul_le_mul_of_nonneg_right aj hs
  rcases h0 with h0|h0 <;>
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hs,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hs]

theorem first_return {s : ℝ} {x : ℕ → ℝ} (hl : 1/50 < s) (hs : s ≤ 1)
    (ht : Tracks s x) (hh : Home x) : 309771/320000 ≤ s := by
  obtain ⟨n,h⟩ := hh 0 1 (by decide) (by decide)
  have ha := adjacent hs ht (by decide : 0 < 15) h
  have hw := winding hs ht hh ha 15 (by decide)
  have hz := ht 0 15 (by decide) (by decide)
  norm_num at hw hz
  rw [abs_le] at hw hz
  have hn : (0:ℝ) < n := by linarith
  have hi : (0:ℤ) < n := by exact_mod_cast hn
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
  linarith

theorem triggered {s r : ℝ} {x y : ℕ → ℝ} (hr : 0 ≤ r) (h : r ≤ s)
    (hs : s ≤ 1) (ta : Tracks r y) (ha : Away y)
    (tt : Tracks s x) (hh : Home x) : 309771/320000 ≤ s :=
  first_return (lt_of_lt_of_le (departure hr ta ha) h) hs tt hh

theorem full_turn {x : ℕ → ℝ} (ht : Tracks 1 x) (i j : ℕ) (hi : i ≤ 15)
    (hj : j ≤ 15) : ∃ m : ℤ, |x j-x i-m| + 1/200 ≤ 61/250 := by
  refine ⟨(j:ℤ)-i, ?_⟩
  push_cast
  have h := ht i j hi hj
  rw [mul_one] at h
  linarith

theorem half_turn {x : ℕ → ℝ} (ht : Tracks (1/2) x) (m : ℤ) :
    1/3 + 1/200 ≤ |x 1-x 0-m| := by
  have h := ht 0 1 (by decide) (by decide)
  norm_num at h
  rw [abs_le] at h
  rw [le_abs]
  by_cases hm : m ≤ 0
  · left
    linarith [show (m:ℝ) ≤ 0 by exact_mod_cast hm]
  · right
    linarith [show (1:ℝ) ≤ m by exact_mod_cast (show 1 ≤ m by omega)]

theorem read_back (y : ℝ) (h : y ≤ 61/250) : y + 1/200 ≤ 249/1000 := by linarith

theorem deadline {x : ℕ → ℝ} (ht : Tracks (309981/310000) x)
    (i j : ℕ) (hi : i ≤ 15) (hj : j ≤ 15) :
    ∃ n : ℤ, |x j - x i - n| + 1/200 ≤ 61/250 := by
  refine ⟨(j:ℤ)-i, ?_⟩
  push_cast
  have u := ht i j hi hj
  have ai : (i:ℝ) ≤ 15 := by exact_mod_cast hi
  have aj : (j:ℝ) ≤ 15 := by exact_mod_cast hj
  rw [abs_le] at u
  rw [← le_sub_iff_add_le, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i, Nat.cast_nonneg (α:=ℝ) j]

theorem extrema :
    (15:ℝ) - (15+5/21)*(309771/320000) - 1/200 = 61/250 ∧
    (15:ℝ) - (15-5/21)*(309981/310000) + 1/200 = 61/250 := by norm_num

theorem time_bounds (s : ℝ) (hl : 309771/320000 ≤ s) (hs : s ≤ 309981/310000) :
    14751*Real.pi/20000 ≤ s*(16*Real.pi/21) ∧
    s*(16*Real.pi/21) ≤ 309981/310000*(16*Real.pi/21) := by
  constructor <;> nlinarith [Real.pi_pos]

theorem recovery_clock : (23:ℝ)/10 < 59*Real.pi/80 := by
  linarith [Real.pi_gt_d2]

theorem sine_margin (x a : ℝ) (ha : 0 ≤ a) (h : a ≤ x) (hu : x ≤ Real.pi-a) :
    a - a^3/6 ≤ Real.sin x := by
  apply (Real.sin_ge_sub_cube ha).trans
  have l : -(Real.pi/2) ≤ a := by linarith [Real.pi_pos]
  rcases le_total x (Real.pi/2) with hl | hr
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two l hl h
  · rw [← Real.sin_pi_sub x]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two l (by linarith) (by linarith)

theorem outer (r : ℝ) (lo : 115/100 ≤ r) (hi : r ≤ 135/100) :
    32/100 ≤ Real.sin (2*r) - 1/10 := by
  have a := sine_margin (2*r) (44/100) (by norm_num) (by linarith)
    (by linarith [Real.pi_gt_d2])
  linarith

theorem middle (r : ℝ) (lo : 45/100 ≤ r) (hi : r ≤ 115/100) :
    64/100 ≤ Real.sin (2*r) - 1/10 := by
  have a := sine_margin (2*r) (84/100) (by norm_num) (by linarith)
    (by linarith [Real.pi_gt_d2])
  linarith

theorem inner (r : ℝ) (lo : 25/100 ≤ r) (hi : r ≤ 45/100) :
    37/100 ≤ Real.sin (2*r) - 1/10 := by
  have a := sine_margin (2*r) (1/2) (by norm_num) (by linarith)
    (by linarith [Real.pi_gt_d2])
  linarith

theorem memory (r : ℝ) (lo : 5/100 ≤ r) (hi : r ≤ 20/100) :
    9/100 ≤ Real.sin (4*r) - 1/10 := by
  have a := sine_margin (4*r) (1/5) (by norm_num) (by linarith)
    (by linarith [Real.pi_gt_d2])
  linarith

theorem recovery_stages :
    (135/100-115/100)/(32/100) + (115/100-45/100)/(64/100) +
    (45/100-25/100)/(37/100) < (23:ℝ)/10 ∧
    (20/100-5/100)/(9/100) < (23:ℝ)/10 := by norm_num

theorem relay (e : ℝ) (h : e ≤ 1/32 + 1/1000) :
    1/4 + 34*e ≤ 135/100 ∧ 5/100 + 4*e ≤ 20/100 := by
  constructor <;> linarith

theorem spring_floor (i j : ℕ) (h : i < j) (x y : ℝ)
    (hx : |x - 63/64*(-10 + 4*(i:ℝ)/3)| ≤ 5/32)
    (hy : |y - 63/64*(-10 + 4*(j:ℝ)/3)| ≤ 5/32) :
    1 ≤ y-x := by
  have a : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast h
  rw [abs_le] at hx hy
  linarith

theorem rushed (t : ℝ) (h : t ≤ 1/5) : Real.pi/2 < 2*34*(3/100)-t := by
  linarith [Real.pi_lt_d2]

theorem error_box (t a b : ℝ) (hu : t ≤ 1/5)
    (ha : |a-34*(3/100)| ≤ 34/310) (hb : |b-34*(3/100)| ≤ 34/310) :
    Real.pi/2 < a-t+b ∧ a+b < Real.pi := by
  rw [abs_le] at ha hb
  constructor <;> linarith [Real.pi_lt_d2, Real.pi_gt_d2]

theorem no_power (x y r : ℝ) (hx : |x-r| ≤ 5/32) (hy : |y-r| ≤ 5/32) :
    |x-y| < 1 := by
  rw [abs_le] at hx hy
  rw [abs_lt]
  constructor <;> linarith

-- If no output word repeats, the first tap must be balanced.
theorem unbalanced (f : Fin 16 → Fin 16) (bit : Fin 16 → ℕ)
    (wrong : (∑ i, bit (f i)) ≠ ∑ i, bit i) :
    ∃ i j, i ≠ j ∧ f i = f j := by
  by_contra! h
  have hf : Function.Injective f := by
    intro i j he
    by_contra hne
    exact h i j hne he
  exact wrong (Equiv.sum_comp (Equiv.ofBijective f
    (Finite.injective_iff_bijective.mp hf)) bit)

theorem three_exposures (p : ℝ) (hp : 0 < p) : 1-p^2/120 < 1 := by
  have h : 0 < p^2 / 120 := by positivity
  linarith

end RayChime
