import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Configuration distance, recovery of the two directions, and scalar
estimates for KIT_AXIS.md. There is no schedule in the graph definition. -/
namespace KitAxis

variable {V : Type} [Fintype V] [DecidableEq V] {E : V → V → Prop}

def Fits (E : V → V → Prop) (x : V → ℤ) : Prop :=
  ∀ i j, E i j → x i ≤ x j ∧ x j ≤ x i + 1

def rise (x : V → ℤ) (i j : V) : ℤ := if j = i then x j + 1 else x j

def d (x y : V → ℤ) : ℤ := ∑ j, |y j - x j|

inductive Walk (E : V → V → Prop) : (V → ℤ) → (V → ℤ) → ℤ → Prop
  | stay {x} : Fits E x → Walk E x x 0
  | one {x i} : Fits E x → Fits E (rise x i) → Walk E x (rise x i) 1
  | rev {x y n} : Walk E x y n → Walk E y x n
  | join {x y z n m} : Walk E x y n → Walk E y z m → Walk E x z (n+m)

omit [DecidableEq V] in
theorem diag (x : V → ℤ) : d x x = 0 := by simp [d]

omit [DecidableEq V] in
theorem sym (x y : V → ℤ) : d x y = d y x := by
  unfold d
  exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _

omit [DecidableEq V] in
theorem triangle (x y z : V → ℤ) : d x z ≤ d x y + d y z := by
  unfold d
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [show z j - x j = (y j - x j) + (z j - y j) by omega]
  exact abs_add_le _ _

theorem delta (x y : V → ℤ) (i : V) :
    d (rise x i) y = d x y + (if x i < y i then -1 else 1) := by
  let v : ℤ := if x i < y i then -1 else 1
  have e : d (rise x i) y = ∑ j, (|y j - x j| + if j = i then v else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i
    · subst j
      by_cases a : x i < y i
      · simp only [rise, ite_true, v, a]
        rw [abs_of_nonneg (by omega : 0 ≤ y i - (x i + 1)),
          abs_of_nonneg (by omega : 0 ≤ y i - x i)]
        omega
      · simp only [rise, ite_true, v, ite_eq_right a]
        rw [abs_of_nonpos (by omega : y i - (x i + 1) ≤ 0),
          abs_of_nonpos (by omega : y i - x i ≤ 0)]
        omega
    · simp [rise, h]
  rw [e, Finset.sum_add_distrib]
  simp [d, v]

theorem lower {x y : V → ℤ} {n : ℤ} (w : Walk E x y n) : d x y ≤ n := by
  induction w with
  | stay => simp [diag]
  | @one x i _ _ => rw [sym, delta, diag]; simp
  | rev _ ih => rw [sym]; exact ih
  | join _ _ ih₁ ih₂ => exact le_trans (triangle _ _ _) (add_le_add ih₁ ih₂)

-- The ranking is any topological numbering with edge gaps in (0,N).
-- It constructs one short walk and need not be available to any site.
structure Ranking (E : V → V → Prop) where
  rank : V → ℤ
  N : ℤ
  pos : 0 < N
  edge : ∀ i j, E i j → rank i < rank j ∧ rank j < rank i + N

theorem available (a : Ranking E) {x y : V → ℤ} (hx : Fits E x) (hy : Fits E y)
    (h : ∃ i, x i < y i) : ∃ i, x i < y i ∧ Fits E (rise x i) := by
  let s := Finset.univ.filter fun i => x i < y i
  have mem (i : V) : i ∈ s ↔ x i < y i := by simp [s]
  obtain ⟨k,hk⟩ := h
  obtain ⟨i,hi,best⟩ := Finset.exists_max_image s
    (fun j => a.rank j - a.N * x j) ⟨k, (mem k).mpr hk⟩
  have deficit := (mem i).mp hi
  refine ⟨i, deficit, ?_⟩
  intro u v uv
  obtain ⟨p,q⟩ := a.edge u v uv
  obtain ⟨r,t⟩ := hx u v uv
  obtain ⟨b,c⟩ := hy u v uv
  by_cases hu : u = i
  · subst u
    have hv : v ≠ i := by intro e; subst v; omega
    have ne : x i ≠ x v := by
      intro e
      have w := best v ((mem v).mpr (by omega))
      rw [e] at w
      omega
    simp only [rise, ite_true, ite_eq_right hv]
    omega
  · by_cases hv : v = i
    · subst v
      have ne : x i ≠ x u + 1 := by
        intro e
        have w := best u ((mem u).mpr (by omega))
        rw [e, mul_add, mul_one] at w
        omega
      simp only [rise, ite_true, ite_eq_right hu]
      omega
    · simpa [rise, hu, hv] using hx u v uv

theorem ascending (a : Ranking E) {x y : V → ℤ} (hx : Fits E x) (hy : Fits E y)
    (le : ∀ i, x i ≤ y i) : Walk E x y (d x y) := by
  suffices ∀ k : ℕ, d x y ≤ (k : ℤ) → Walk E x y (d x y) from
    this (d x y).toNat (by omega)
  intro k
  induction k generalizing x with
  | zero =>
    intro h
    have eq : x = y := by
      funext j
      have w : |y j - x j| ≤ d x y :=
        Finset.single_le_sum (f := fun i => |y i - x i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)
      have := le_abs_self (y j - x j)
      have := le j
      omega
    subst y
    rw [diag]
    exact Walk.stay hx
  | succ k ih =>
    intro h
    by_cases eq : x = y
    · subst y; rw [diag]; exact Walk.stay hx
    have small : ∃ i, x i < y i := by
      by_contra none
      apply eq
      funext j
      exact le_antisymm (le j) (le_of_not_gt (fun h' => none ⟨j,h'⟩))
    obtain ⟨i,hi,ok⟩ := available a hx hy small
    have w (j : V) : rise x i j ≤ y j := by
      by_cases e : j = i
      · subst j; simp [rise]; omega
      · simpa [rise, e] using le j
    have l := delta x y i
    rw [ite_eq_left hi] at l
    have tail := ih ok w (by omega)
    have all := Walk.join (Walk.one hx ok) tail
    rwa [show 1 + d (rise x i) y = d x y by omega] at all

theorem shortest (a : Ranking E) {x y : V → ℤ} (hx : Fits E x) (hy : Fits E y) :
    Walk E x y (d x y) ∧ ∀ k, Walk E x y k → d x y ≤ k := by
  let z := fun i => max (x i) (y i)
  have hz : Fits E z := by
    intro i j e
    have h := hx i j e
    have g := hy i j e
    unfold z
    omega
  have l : d x z + d y z = d x y := by
    unfold d
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold z
    rcases le_total (x i) (y i) with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h]; simp [abs_sub_comm (x i) (y i)]
  refine ⟨?_, fun _ w => lower w⟩
  rw [← l]
  exact Walk.join (ascending a hx hz (fun i => le_max_left _ _))
    (Walk.rev (ascending a hy hz (fun i => le_max_right _ _)))

-- A connected graph has a crossing for every proper cut. The budget is
-- supplied by summing base graph distances from a zero of a unit slope.
structure Width (E : V → V → Prop) (W : ℤ) : Prop where
  cut : ∀ S : V → Prop, (∃ i, S i) → (∃ j, ¬ S j) →
    ∃ i j, S i ∧ ¬ S j ∧ (E i j ∨ E j i)
  budget : ∀ f : V → ℤ, (∀ i j, E i j → |f j - f i| ≤ 1) →
    (∃ i, f i = 0) → ∑ i, |f i| ≤ W

omit [DecidableEq V] in
theorem far {W : ℤ} (w : Width E W) {x y : V → ℤ} (hx : Fits E x) (hy : Fits E y)
    (h : W < d x y) : (∀ i, x i < y i) ∨ (∀ i, y i < x i) := by
  let f := fun i => y i - x i
  have slope (i j) (e : E i j) : |f j - f i| ≤ 1 := by
    obtain ⟨a,b⟩ := hx i j e
    obtain ⟨c,g⟩ := hy i j e
    unfold f
    rw [abs_le]
    omega
  have nz (i : V) : f i ≠ 0 := by
    intro eq
    exact (not_le_of_gt h) (w.budget f slope ⟨i, eq⟩)
  by_cases p : ∃ i, 0 < f i
  · left
    intro k
    by_contra h'
    have low : ¬ 0 < f k := by unfold f; omega
    obtain ⟨i,j,hi,hj,e⟩ := w.cut (fun i => 0 < f i) p ⟨k,low⟩
    have t := nz j
    rcases e with ij | ji
    · have z := abs_le.mp (slope i j ij)
      omega
    · have z := abs_le.mp (slope j i ji)
      omega
  · right
    intro i
    have a : ¬ 0 < f i := fun hi => p ⟨i,hi⟩
    have b := nz i
    unfold f at a b
    omega

-- For a remote target, all possible increases go closer together,
-- and all possible decreases go farther together, or conversely.
theorem compass {W : ℤ} (w : Width E W) {x y : V → ℤ} (hx : Fits E x)
    (hy : Fits E y) (h : W < d x y) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (∀ i, d (rise x i) y = d x y - s) ∧
      (∀ z i, rise z i = x → d z y = d x y + s) := by
  rcases far w hx hy h with pos | neg
  · refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · intro i
      rw [delta, ite_eq_left (pos i)]
      omega
    · intro z i hz
      have u := pos i
      rw [← hz] at u
      simp [rise] at u
      rw [← hz, delta, ite_eq_left (by omega : z i < y i)]
      omega
  · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
    · intro i
      rw [delta, ite_eq_right (not_lt_of_ge (neg i).le)]
      omega
    · intro z i hz
      have u := neg i
      rw [← hz] at u
      simp [rise] at u
      rw [← hz, delta, ite_eq_right (by omega : ¬ z i < y i)]
      omega

-- Local detailed balance and the translation estimate.
theorem balance (m p q g : ℝ) (hq : 0 < q) :
    m * (p*g) = (m*(p/q)) * (q*g) := by
  rw [← mul_assoc, ← mul_assoc, mul_assoc m (p/q) q, div_mul_cancel₀ _ hq.ne']

theorem squares (r x y : ℝ) :
    r*(x-y)^2 - (r-r^2)*x^2 - (r-1)*y^2 = (r*x-y)^2 := by ring

theorem gap (r M D : ℝ) (hr : 0 < r)
    (h : 0 ≤ r*D - (r-r^2)*M - (r-1)*(r^2*M)) :
    (1-r)^2*M ≤ D := by
  apply le_of_mul_le_mul_left _ hr
  linarith only [h]

theorem comparison (r M D C B K L : ℝ) (hr : 0 < r) (hB : 0 < B)
    (hL : L ≤ B*M) (hd : D ≤ K*C)
    (h : 0 ≤ r*D - (r-r^2)*M - (r-1)*(r^2*M)) :
    (1-r)^2 * L ≤ B*K*C := by
  calc
    _ ≤ (1-r)^2 * (B*M) := mul_le_mul_of_nonneg_left hL (sq_nonneg _)
    _ = B * ((1-r)^2 * M) := by ring
    _ ≤ B * (K*C) := mul_le_mul_of_nonneg_left ((gap r M D hr h).trans hd) hB.le
    _ = _ := by ring

theorem join_bias (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    1 < (a/b)*(c/d) ↔ b*d < a*c := by
  rw [div_mul_div_comm, one_lt_div (mul_pos hb hd)]

def flip (j : V) (x : V → Bool) : V → Bool :=
  fun i => if i = j then !(x i) else x i

omit [Fintype V] in
theorem flip_twice (j : V) (x : V → Bool) : flip j (flip j x) = x := by
  funext i
  by_cases h : i = j <;> simp [flip, h]

omit [Fintype V] in
theorem unchanged (j : V) (x : V → Bool) {i : V} (h : i ≠ j) :
    flip j x i = x i := by simp [flip,h]

def bitSum (x : V → Bool) : ℤ := ∑ i, if x i then 1 else 0

theorem parity_exchange (j : V) (x : V → Bool) :
    bitSum (flip j x) % 2 = 1 - bitSum x % 2 := by
  let v : ℤ := if x j then -1 else 1
  have e : bitSum (flip j x) = ∑ i, ((if x i then (1:ℤ) else 0) + if i = j then v else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i = j
    · subst i
      cases a : x j <;> simp [flip, v, a]
    · simp [flip, h]
  rw [e, Finset.sum_add_distrib]
  have w : (∑ i : V, if i = j then v else 0) = v := by simp
  rw [w]
  change (bitSum x + v) % 2 = _
  unfold v
  split <;> omega

theorem founder (p a b f : ℝ) :
    (p*(1-p)/f)*(a+b) + (p*(1-p)-p*(1-p)/f)*a =
      p*(1-p)*(a+b/f) := by
  simp only [div_eq_mul_inv]
  ring

theorem bridge (a b : ℝ) (la : -15.050 < a) (ua : a < -15.049)
    (lb : 33.234 < b) (ub : b < 33.235) :
    a < 0 ∧ 0 < a+b/2 ∧ a+b/3 < 0 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem parity_return (a b : ℝ) (la : 259 < a) (ua : a < 260)
    (lb : 87 < b) (ub : b < 88) :
    302 < a+b/2 ∧ a+b/2 < 304 := by constructor <;> linarith

-- The two-sided spectral bound uses positivity of the transition kernel,
-- not the nonnegativity of the operator spectrum.
theorem both_sides (inner absolute cap : ℝ) (h : |inner| ≤ absolute)
    (ha : absolute ≤ cap) : -cap ≤ inner ∧ inner ≤ cap := abs_le.mp (h.trans ha)

theorem polarization (a b c r u v : ℝ)
    (plus : |a| ≤ r*u) (minus : |b| ≤ r*v) (par : u+v = 4)
    (cross : a-b = 4*c) : |c| ≤ r := by
  obtain ⟨p,q⟩ := abs_le.mp plus
  obtain ⟨s,t⟩ := abs_le.mp minus
  rw [abs_le]
  have h := congrArg (fun x : ℝ => r*x) par
  constructor <;> linarith

end KitAxis
