import Mathlib

/-! Reversible packet moves on one directed circuit, and the payoff of
swapping outlets. KIT_SPLICE.md supplies the stationary and selection laws. -/
namespace KitSplice
open Finset
section Ring
variable {V : Type} [Fintype V] [DecidableEq V]
variable (p : Equiv.Perm V) (q : V → ℕ) (K : ℕ)

def Legal (x : V → ℕ) : Prop :=
  ∀ i, x i ≤ K ∧ x i ≤ x (p i) + q i

def bump (x : V → ℕ) (i j : V) := x j + if j = i then 1 else 0

/-- The forward edge moves one carrier and increments just its source counter. -/
def Enabled (x : V → ℕ) (i : V) : Prop :=
  x i < K ∧ x i < x (p i) + q i

inductive Built : (V → ℕ) → Prop
  | empty : Built (fun _ => 0)
  | push {x : V → ℕ} {i : V} (h : Built x) (e : Enabled p q K x i) :
      Built (bump x i)

omit [Fintype V] in
theorem legal_push {x : V → ℕ} {i : V} (hx : Legal p q K x)
    (e : Enabled p q K x i) : Legal p q K (bump x i) := by
  intro j
  obtain ⟨hi,hi'⟩ := e
  have ⟨hj,hj'⟩ := hx j
  unfold bump
  split_ifs <;> subst_vars <;> omega

omit [Fintype V] in
theorem built_legal {x : V → ℕ} (h : Built p q K x) : Legal p q K x := by
  induction h with
  | empty => intro; simp
  | push _ e ih => exact legal_push p q K ih e

omit [DecidableEq V] in
/-- An unfinished site with no carrier forces its predecessor to be unfinished.
If every unfinished site stalls, the whole circuit would be empty of carriers. -/
theorem can_push (cycle : ∀ i j, ∃ m : ℕ, (p^[m]) i = j)
    (seed : 0 < ∑ i, q i) {x y : V → ℕ} (hy : Legal p q K y)
    (h : ∃ i, x i < y i) : ∃ i, x i < y i ∧ Enabled p q K x i := by
  by_contra! none
  have stuck (i : V) (hi : x i < y i) : x (p i) + q i ≤ x i := by
    have a := (hy i).1
    have b := none i hi
    unfold Enabled at b
    omega
  obtain ⟨i,hi⟩ := h
  have all (j : V) : x j < y j := by
    obtain ⟨m,rfl⟩ := cycle i j
    induction m with
    | zero => exact hi
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have a := stuck _ ih
      have b := (hy ((p^[m]) i)).2
      omega
  have bad : ∑ i, (x (p i) + q i) ≤ ∑ i, x i := sum_le_sum fun j _ => stuck j (all j)
  rw [sum_add_distrib, Equiv.sum_comp p x] at bad
  omega

theorem complete (cycle : ∀ i j, ∃ m : ℕ, (p^[m]) i = j)
    (seed : 0 < ∑ i, q i) {y : V → ℕ} (hy : Legal p q K y) : Built p q K y := by
  suffices aux : ∀ N : ℕ, ∀ x, Built p q K x → (∀ i, x i ≤ y i) →
      (∑ i, x i) + N = ∑ i, y i → Built p q K y by
    exact aux (∑ i, y i) _ .empty (fun i => Nat.zero_le _) (by simp)
  intro N
  induction N with
  | zero =>
    intro x hx hxy hsum
    have eq : x = y := by
      funext i
      by_contra h
      have lt : ∑ i, x i < ∑ i, y i :=
        sum_lt_sum (fun j _ => hxy j) ⟨i,mem_univ _,lt_of_le_of_ne (hxy i) h⟩
      omega
    exact eq ▸ hx
  | succ n ih =>
    intro x hx hxy hsum
    have rem : ∃ i, x i < y i := by
      by_contra! h
      have le : ∑ i, y i ≤ ∑ i, x i := sum_le_sum fun i _ => h i
      omega
    obtain ⟨i,hi,e⟩ := can_push p q K cycle seed hy rem
    apply ih (bump x i) (.push hx e)
    · intro j
      have := hxy j
      unfold bump
      split <;> subst_vars <;> omega
    · simp only [bump, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
      omega

omit [Fintype V] in
theorem no_seed {x : V → ℕ} (h : Built p (fun _ => 0) K x) : x = fun _ => 0 := by
  induction h with
  | empty => rfl
  | push _ e ih => subst_vars; simp [Enabled] at e

/-- Telescope along any simple upstream arc. -/
theorem count_band {x : V → ℕ} (hx : Legal p q K x) (i : V) (m : ℕ)
    (inj : Set.InjOn (fun j => (p^[j]) i) (↑(range m) : Set ℕ)) :
    x i ≤ x ((p^[m]) i) + ∑ j, q j := by
  have chain (l : ℕ) : x i ≤ x ((p^[l]) i) + ∑ j ∈ range l, q ((p^[j]) i) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Function.iterate_succ_apply',sum_range_succ]
      have h := (hx ((p^[l]) i)).2
      omega
  refine (chain m).trans (Nat.add_le_add_left ?_ _)
  rw [← sum_image inj]
  exact sum_le_sum_of_subset (subset_univ _)

/-- Complement storage and reflect the orientation. -/
def reflect (s : V → V) (x : V → ℕ) (i : V) := K - x (p (s i))

omit [Fintype V] [DecidableEq V] in
theorem reflect_legal (s : V → V) (rev : ∀ i, p (s (p i)) = s i)
    {x : V → ℕ} (hx : Legal p q K x) :
    Legal p (q ∘ s) K (reflect p K s x) := by
  intro i
  simp only [reflect, Function.comp_apply, rev]
  have a := hx (s i)
  omega

omit [Fintype V] [DecidableEq V] in
theorem reflect_twice (s : V → V) (hs : Function.Involutive s)
    (rev : ∀ i, p (s (p i)) = s i) {x : V → ℕ} (hx : Legal p q K x) :
    reflect p K s (reflect p K s x) = x := by
  funext i
  simp only [reflect, rev, hs i]
  have a := (hx i).1
  omega

theorem mean_pair {A : Type} [Fintype A] (z : A → ℕ) (e : Equiv.Perm A)
    (pair : ∀ i, z i + z (e i) = K) :
    2 * ∑ i, z i = Fintype.card A * K := by
  have h := sum_congr (s₁ := (univ : Finset A)) rfl (fun i _ => pair i)
  rw [sum_add_distrib, Equiv.sum_comp e z] at h
  simpa [two_mul] using h
end Ring

noncomputable section

/-- Stationary service in units of K/(2n²), two independent placements. -/
def gain (n s : ℝ) := n^2 - (n-s)^2

theorem endpoint (n a b : ℝ) :
    gain n (a+b) - gain n a = b*(2*(n-a-b)+b) := by unfold gain; ring

theorem local_margin {n a b : ℝ} (hb : 1 ≤ b) (hs : a+b ≤ n) :
    1 ≤ gain n (a+b) - gain n a := by
  rw [endpoint]
  nlinarith

theorem collective (n a b : ℝ) :
    a*(gain n (a+b)-gain n a) + b*(gain n (a+b)-gain n b) =
    a*b*(4*n-3*(a+b)) := by unfold gain; ring

theorem collective_pos {n a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a+b ≤ n) :
    0 < a*(gain n (a+b)-gain n a) + b*(gain n (a+b)-gain n b) := by
  rw [collective]
  exact mul_pos (mul_pos ha hb) (by linarith)

/-- At fee two, every merge leaving a site outside is affordable. -/
theorem premature {n a b : ℝ} (hb : 1 ≤ b) (hs : a+b+1 ≤ n) :
    2 < gain n (a+b) - gain n a := by
  rw [endpoint]
  nlinarith

theorem last_gain (a b : ℝ) :
    gain (a+b) (a+b) - gain (a+b) a = b^2 := by
  rw [endpoint]
  ring

theorem singleton_veto (a : ℝ) :
    gain (a+1) (a+1) - gain (a+1) a < 2 := by rw [last_gain]; norm_num

theorem last_pair {a b : ℝ} (hb : 2 ≤ b) :
    2 < gain (a+b) (a+b) - gain (a+b) a := by rw [last_gain]; nlinarith

/-- Uniform deficit bounds for a largest loop of size n-k.
  z = k/n and h is the remaining loops' aggregate contribution to the deficit. -/
theorem large_loop {z h : ℝ} (hz : z ∈ Set.Icc (0:ℝ) (1/2))
    (hh : z*(1-z)^2 ≤ h ∧ h ≤ z) :
    z/4 ≤ (1-z)*z^2+h ∧ |(1-z)*z^2+h-z| ≤ z^2 := by
  have hz0 := hz.1
  have hz1 := hz.2
  have lo : z-z^2 ≤ (1-z)*z^2+h := by linarith [hh.1]
  constructor
  · nlinarith
  · rw [abs_le]
    constructor
    · linarith
    · linarith [hh.2, pow_nonneg hz0 3]

/-- A bilateral contract can pay both fees from just the two endpoint
gains. No contributions from the other sites are needed. -/
theorem pooled {n a b : ℝ} (hn : 4 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hs : a+b ≤ n) :
    4 < (gain n (a+b) - gain n a) + (gain n (a+b) - gain n b) := by
  unfold gain
  nlinarith [sq_nonneg (a-b), mul_nonneg (show 0 ≤ n-a-b by linarith)
    (show 0 ≤ 3*(a+b)-4 by linarith)]

theorem odds_gain {x w v : ℝ} (hx : 0 < x) (h : 0 < v) (h' : v < w) :
    x < x*w/v := by
  rw [lt_div_iff₀ h]
  exact mul_lt_mul_of_pos_left h' hx

/-- The large-loop endpoint vetoes the final singleton even when the
whole population would gain after both fees. -/
theorem cooperation_gap {n : ℝ} (hn : 4 ≤ n) :
    (gain n n - gain n (n-1) < 2) ∧
    4 < (n-1)*(gain n n - gain n (n-1)) + (gain n n - gain n 1) := by
  unfold gain
  constructor <;> nlinarith
end
end KitSplice
