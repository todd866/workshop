import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Periodic contact codes in KIT_REGISTER.md.
The corrector, channel algebra, homometry and long-run score bounds
are separate from the analytical arguments about random paths. -/
namespace KitRegister
noncomputable section

def left : List ℤ := [0,1,2,6,8,11]
def right : List ℤ := [0,1,6,7,9,11]

def differences (a : List ℤ) := a.flatMap fun i => a.map fun j => i-j

theorem same_pairs : (differences left).Perm (differences right) := by
  decide +kernel

-- For a signed difference between block indices, enumerate all differences
-- between the positions within the two blocks, then reduce modulo the period.
def expanded (m L : ℤ) (offsets : List ℤ) (blocks : List ℤ) :=
  (differences blocks).flatMap (fun d => offsets.map fun e => (m*d+e)%L)

theorem substitute {A B : List ℤ} (h : A.Perm B) (f : ℤ → List ℤ) :
    (A.flatMap f).Perm (B.flatMap f) := by
  induction h with
  | nil => simp
  | cons i _ ih => simpa only [List.flatMap_cons] using (List.Perm.refl (f i)).append ih
  | swap i j l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append List.perm_append_comm (List.Perm.refl _)
  | trans _ _ u v => exact u.trans v

theorem same_lags (m L d : ℤ) (offsets : List ℤ) :
    (expanded m L offsets left).count d = (expanded m L offsets right).count d :=
  (substitute same_pairs (fun k => offsets.map fun e => (m*k+e)%L)).count_eq d

-- Periodic corrector. b is the increment on the forward edge,
-- c the increment on the previous edge, r is the local channel count.
theorem outside (r b c v : ℝ) (h : r*b - 2*c = v) :
    5 - 1 - r*b + 2*c = 4-v := by linarith

theorem inside (r s b c v : ℝ) (h : r*b - 2*c = v)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hb : 0 ≤ b) :
    4-v ≤ 5*s - 1 - b + 2*c := by nlinarith

theorem shifted (r b c t : ℝ) (h : r*b - 2*c = t) (u : ℝ) :
    (r+u)*b - 2*c = t+u*b := by linarith

theorem cell_balance (g f z : ℝ)
    (h : -3*g/4 + f+z = 0) :
    3*(g+f) = 7*(f+z)-3*z := by linarith

def bad (h w : ℝ) := h*(1+w)-1

theorem bad_step (h w : ℝ) : 2*bad h w + 1 = bad (2*h) w := by
  unfold bad
  ring

theorem bad_gain (h w : ℝ) : bad h w - w = (h-1)*(1+w) := by
  unfold bad
  ring

theorem squeeze (h k u v : ℝ) (hk : 0 < k) (_hu : 0 ≤ u)
    (hp : k*(1+u) ≥ v) (hv : 0 ≤ v) (hh : 4*k ≤ h) (a : ℝ) (ha : a*h = v) :
    4*a ≤ 1+u := by
  have hp' : 0 < h := by linarith
  have hn : 0 ≤ a := by
    by_contra! hn
    have := mul_neg_of_neg_of_pos hn hp'
    linarith
  nlinarith

theorem four_runs (h g a b c d : ℝ) (hh : 4 ≤ h) (hg : h^2 ≤ g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ab : b*h^8 = bad (h^2) a)
    (bc : c*h^2 = bad (h^2) b)
    (cd : d*h^2 = bad h c)
    (da : a*g = bad h d) :
    a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 2 ∧ d ≤ 1 := by
  have H : 0 < h := by linarith
  have H2 : 0 < h^2 := by positivity
  have H8 : 4*h^2 ≤ h^8 := by
    have step : 4 ≤ h^6 := by
      have r := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hh 6
      linarith
    nlinarith [mul_le_mul_of_nonneg_right step H2.le]
  have r1 := squeeze _ _ _ _ H2 ha (by unfold bad; linarith : h^2*(1+a) ≥ bad (h^2) a)
    (by rw [← ab]; positivity) H8 b ab
  have r2 : c ≤ 1+b := by
    apply le_of_mul_le_mul_right _ H2
    unfold bad at bc
    linarith
  have r3 := squeeze _ _ _ _ H hc (by unfold bad; linarith : h*(1+c) ≥ bad h c)
    (by rw [← cd]; positivity) (show 4*h ≤ h^2 by nlinarith) d cd
  have r4 := squeeze _ _ _ _ H hd (by unfold bad; linarith : h*(1+d) ≥ bad h d)
    (by rw [← da]; exact mul_nonneg ha (by linarith)) (show 4*h ≤ g by nlinarith) a da
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem small_gain (h a b c d : ℝ) (hh : 4 ≤ h)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 2) (hd : d ≤ 1) :
    (h^2-1)*(1+a) + (h^2-1)*(1+b) + (h-1)*(1+c) + (h-1)*(1+d) ≤
    4*h^2 + 5*h := by
  have h2 : 0 ≤ h^2-1 := by nlinarith
  have h1 : 0 ≤ h-1 := by linarith
  linarith [mul_le_mul_of_nonneg_left ha h2,mul_le_mul_of_nonneg_left hb h2,
    mul_le_mul_of_nonneg_left hc h1,mul_le_mul_of_nonneg_left hd h1]

def denominator (h m j : ℝ) := 3*(256*h^2)+49*j-126*m

theorem separated (h m j k v u : ℝ) (hh : 128 ≤ h) (hm : 0 ≤ m) (hm' : m ≤ h)
    (hj : h^3-1 ≤ j) (hk : k ≤ 4*h^2+5*h) (h0 : 0 ≤ k)
    (hv : denominator h m j * v = 18*(256*h^2))
    (hu : denominator h m k * u = 18*(256*h^2)) :
    v < 2/3 ∧ 4 < u := by
  have hs : 128*h ≤ h^2 := by nlinarith
  have ht : 128*h^2 ≤ h^3 := by nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg h)]
  have p : 0 < denominator h m k := by unfold denominator; linarith
  have q : 0 < denominator h m j := by unfold denominator; linarith
  constructor
  · apply lt_of_mul_lt_mul_left _ q.le
    rw [hv]
    unfold denominator
    linarith
  · apply lt_of_mul_lt_mul_left _ p.le
    rw [hu]
    unfold denominator
    linarith

-- Flow per actual transfer when x pulls ahead, and its effect on group scores.
def one (v : ℝ) := 4/(10+v)
def two (v : ℝ) := v/(10+v)
def score (f x y : ℝ) := x + y/f

theorem escape_rate (v a b t : ℝ) (hv : -1 ≤ v) (hx : a = 4*t)
    (hy : b = v*t) (hc : a+b+6*t=1) : a = one v ∧ b = two v := by
  have h : 0 < 10+v := by linarith
  have g : (10+v)*t=1 := by linarith
  unfold one two
  constructor
  · rw [eq_div_iff h.ne', hx]
    linarith
  · rw [eq_div_iff h.ne', hy]
    linarith [congrArg (fun u => v*u) g]

theorem common_rate (x t : ℝ) (h : 4*t < x) (hn : 2*x+6*t=1)
    (hz : 128*x ≤ 38) : 2/7 < x ∧ x ≤ 19/64 := by constructor <;> linarith

theorem adjust (f u v : ℝ) (hu : -1 ≤ u) (hv : -1 ≤ v) (hf : 0 < f) :
    (score f (one v) (two v) - score f (one u) (two u)) *
      (f*(10+v)*(10+u)) = (10-4*f)*(v-u) := by
  have p : 0 < 10+u := by linarith
  have q : 0 < 10+v := by linarith
  unfold score one two
  field_simp
  ring

theorem ascent (u v : ℝ) (hu : -1 ≤ u) (hv : u < v) :
    score 2 (one u) (two u) < score 2 (one v) (two v) ∧
    score 3 (one v) (two v) < score 3 (one u) (two u) ∧ one v < one u := by
  have p : 0 < 10+u := by linarith
  have q : 0 < 10+v := by linarith
  have t := adjust 2 u v hu (by linarith) (by norm_num)
  have s := adjust 3 u v hu (by linarith) (by norm_num)
  refine ⟨?_,?_,?_⟩
  · have z : 0 < (2:ℝ)*(10+v)*(10+u) := by positivity
    by_contra! he
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) z.le]
  · have z : 0 < (3:ℝ)*(10+v)*(10+u) := by positivity
    by_contra! he
    linarith [mul_nonneg (sub_nonneg.mpr he) z.le]
  · unfold one
    rw [div_lt_div_iff₀ q p]
    linarith

theorem entry (v s : ℝ) (hv : -1 ≤ v) (hu : v ≤ 4) (hs : 2/7 < s) :
    score 2 (one v) (two v) < score 2 s s := by
  have p : 0 < 10+v := by linarith
  have q := adjust 2 v 4 hv (by norm_num) (by norm_num)
  have h : score 2 (one v) (two v) ≤ score 2 (one 4) (two 4) := by
    by_contra! g
    have z : 0 < (2:ℝ)*(10+4)*(10+v) := by positivity
    linarith [mul_neg_of_neg_of_pos (sub_neg.mpr g) z]
  apply lt_of_le_of_lt h
  norm_num [score,one,two]
  linarith

theorem reversal (v s : ℝ) (hv : -1 ≤ v) (hu : v < 2/3) (hs : 2/7 < s)
    (ht : s ≤ 19/64) :
    s < one v ∧ two v < s ∧ score 2 (one v) (two v) < score 2 s s ∧
    score 3 s s < score 3 (one v) (two v) := by
  have p : 0 < 10+v := by linarith
  refine ⟨?_,?_,entry v s hv (by linarith) hs,?_⟩
  · apply lt_of_le_of_lt ht
    unfold one
    rw [lt_div_iff₀ p]
    linarith
  · apply lt_trans _ hs
    unfold two
    rw [div_lt_iff₀ p]
    linarith
  · apply lt_of_le_of_lt _ (ascent v (2/3) hv hu).2.1
    norm_num [score,one,two]
    linarith

-- A cyclic word has a permutation P giving the next index. The old
-- forward corrector b and a backward corrector c for the new word give
-- an exact, strictly positive benefit for every nonempty set of repairs.
theorem repair {ι : Type} [Fintype ι] (P : Equiv.Perm ι)
    (r s b c : ι → ℝ) (u v : ℝ)
    (old : ∀ i, r i * b i - 2*b (P.symm i) = u)
    (rev : ∀ i, s i * c i - 2*c (P i) = v)
    (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (same : ∑ i, b i = ∑ i, c i)
    (inc : ∀ i, r i ≤ s i) (j : ι) (strict : r j < s j) :
    u < v := by
  have cyc : (∑ i, c i * b (P.symm i)) = ∑ i, c (P i) * b i := by
    have h := Equiv.sum_comp P (fun i => c i * b (P.symm i))
    simpa only [Equiv.symm_apply_apply] using h.symm
  have row (i : ι) :
      (s i-r i)*b i*c i = v*b i-u*c i + 2*(c (P i)*b i) - 2*(c i*b (P.symm i)) := by
    rw [← old i, ← rev i]
    ring
  have hsum : 0 < ∑ i, (s i-r i)*b i*c i := by
    apply Finset.sum_pos'
    · intro i _
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (inc i)) (hb i).le) (hc i).le
    · exact ⟨j,Finset.mem_univ _,mul_pos (mul_pos (sub_pos.mpr strict) (hb j)) (hc j)⟩
  simp_rw [row] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    cyc, same] at hsum
  by_contra! he
  have H : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => (hc i).le
  linarith [mul_le_mul_of_nonneg_right he H]

-- A finite, directed chain of successful single-site repairs either
-- reaches the locked set or can continue improving. No crossing reward.
theorem first_lock (v x y : ℕ → ℝ) (n : ℕ) (endpt : 4 < v n)
    (rates : ∀ i, -1 ≤ v i)
    (unlocked : ∀ i, v i ≤ 4 → x i = one (v i) ∧ y i = two (v i))
    (locked : ∀ i, 4 < v i → x i = y i ∧ 2/7 < y i)
    (grow : ∀ i, i < n → v i < v (i+1)) :
    ∃ j ≤ n, 4 < v j ∧ ∀ i < j,
      score 2 (x i) (y i) < score 2 (x (i+1)) (y (i+1)) := by
  classical
  have h : ∃ k, 4 < v k := ⟨n,endpt⟩
  let j := Nat.find h
  have hj : j ≤ n := Nat.find_min' h endpt
  refine ⟨j,hj,Nat.find_spec h,?_⟩
  intro i hi
  have a : v i ≤ 4 := le_of_not_gt (Nat.find_min h hi)
  obtain ⟨b,c⟩ := unlocked i a
  rw [b,c]
  rcases le_or_gt (v (i+1)) 4 with d|d
  · obtain ⟨f,g⟩ := unlocked (i+1) d
    rw [f,g]
    exact (ascent _ _ (rates i) (grow i (lt_of_lt_of_le hi hj))).1
  · obtain ⟨f,g⟩ := locked (i+1) d
    rw [f]
    exact entry _ _ (rates i) a g

end
end KitRegister
