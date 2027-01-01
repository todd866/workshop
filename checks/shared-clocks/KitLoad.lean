import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Workload-driven turn order in KIT_LOAD.md. The loop bound takes local
    precedence as a hypothesis for a closed chain of funded, aligned links. -/
namespace KitLoad
open scoped Function

-- x left, q-1-x right. Leader pays before the new packet arrives.
theorem sole_payer (q k x : ℕ) (h : k < q) (hx : x < q) :
    (q-k ≤ q-1-x ↔ x < k) ∧ (k ≤ x ↔ ¬ q-k ≤ q-1-x) := by omega

def next (q k x : ℕ) := if k ≤ x then x-k else x+q-k

theorem left_first (q k x : ℕ) (h : k ≤ x) (hx : x < q) :
    next q k x = x-k ∧ q-1-x+q-(q-k) = q-1-next q k x := by
  unfold next
  split <;> omega

theorem right_first (q k x : ℕ) (h : x < k) (hk : k < q) :
    next q k x = x+q-k ∧ q-1-x-(q-k) = q-1-next q k x := by
  unfold next
  split <;> omega

theorem bounded (q k x : ℕ) (h : k < q) (hx : x < q) : next q k x < q := by
  unfold next
  split <;> omega

theorem inverse (q k x : ℕ) (h : k < q) (hx : x < q) :
    (next q k x + k) % q = x := by
  unfold next
  split
  · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hx]
  · rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hx]

def state (q k x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => next q k (state q k x n)

theorem stays (q k x n : ℕ) (hk : k < q) (hx : x < q) : state q k x n < q := by
  induction n with
  | zero => exact hx
  | succ n ih => exact bounded q k _ hk ih

theorem ledger (q k x n : ℕ) (hk : k < q) (hx : x < q) :
    state q k x n + n*k ≡ x [MOD q] := by
  induction n with
  | zero => simp [state, Nat.ModEq]
  | succ n ih =>
    have tick : state q k x (n+1) + k ≡ state q k x n [MOD q] := by
      rw [Nat.ModEq, state, inverse q k _ hk (stays q k x n hk hx),
        Nat.mod_eq_of_lt (stays q k x n hk hx)]
    rw [Nat.succ_mul, Nat.add_comm (n*k), ← Nat.add_assoc]
    exact (tick.add_right _).trans ih

theorem same_iff (q k x a b : ℕ) (hk : k < q) (hx : x < q) (hc : q.Coprime k) :
    state q k x a = state q k x b ↔ a ≡ b [MOD q] := by
  have both := (ledger q k x a hk hx).trans (ledger q k x b hk hx).symm
  constructor
  · intro he
    rw [he] at both
    exact Nat.ModEq.cancel_right_of_coprime hc (Nat.ModEq.add_left_cancel' _ both)
  · intro he
    exact (Nat.ModEq.add_right_cancel (he.mul_right k) both).eq_of_lt_of_lt
      (stays q k x a hk hx) (stays q k x b hk hx)

theorem hits (q k x y : ℕ) (hk : k < q) (hx : x < q) (hy : y < q)
    (hc : q.Coprime k) : ∃ n < q, state q k x n = y := by
  let f : Fin q → Fin q := fun n => ⟨state q k x n.val, stays q k x n.val hk hx⟩
  have hi : Function.Injective f := by
    intro a b h
    have e : state q k x a.val = state q k x b.val := congrArg Fin.val h
    exact Fin.ext (((same_iff q k x a.val b.val hk hx hc).mp e).eq_of_lt_of_lt a.isLt b.isLt)
  obtain ⟨n,hn⟩ := Finite.surjective_of_injective hi (⟨y,hy⟩ : Fin q)
  exact ⟨n.val, n.isLt, congrArg Fin.val hn⟩

-- All vectors on a tree, including a uniformly oriented obstruction on a loop.
theorem joint {ι : Type} (q k x y : ι → ℕ) (t : Finset ι)
    (hk : ∀ i, k i < q i) (hx : ∀ i, x i < q i) (hy : ∀ i, y i < q i)
    (hc : ∀ i, (q i).Coprime (k i))
    (pp : Set.Pairwise (↑t : Set ι) (Nat.Coprime on q)) :
    ∃ n < ∏ i ∈ t, q i, ∀ i ∈ t, state (q i) (k i) (x i) n = y i := by
  choose a ha using fun i => hits (q i) (k i) (x i) (y i) (hk i) (hx i) (hy i) (hc i)
  have hp : ∀ i ∈ t, q i ≠ 0 := fun i _ => Nat.ne_of_gt (Nat.zero_lt_of_lt (hk i))
  let n := Nat.chineseRemainderOfFinset a q t hp pp
  refine ⟨n.val, Nat.chineseRemainderOfFinset_lt_prod a q hp pp, ?_⟩
  intro i hi
  exact ((same_iff _ _ _ _ _ (hk i) (hx i) (hc i)).mpr (n.property i hi)).trans (ha i).2

theorem loop_barrier {ι : Type} [Fintype ι] (q k x : ι → ℕ) (neighbour : ι → ι)
    (hk : ∀ i, k i < q i) (pos : ∀ i, 0 < k i)
    (hx : ∀ i, x i < q i) (hc : ∀ i, (q i).Coprime (k i))
    (pp : Set.Pairwise (↑(Finset.univ : Finset ι) : Set ι) (Nat.Coprime on q))
    (count : ℕ → ι → ℕ) (init : ∀ i, count 0 i = 0)
    (step : ∀ n i, count (n+1) i ≤ count n i + 1)
    (waits : ∀ n i, count n i < count (n+1) i →
      state (q i) (k i) (x i) (count n i) < k i → count n i < count n (neighbour i)) :
    ∃ j < ∏ i, q i, ∀ n i, count n i ≤ j := by
  obtain ⟨j,limit,bad⟩ := joint q k x (fun _ => 0) Finset.univ hk hx
    (fun i => Nat.zero_lt_of_lt (hk i)) hc pp
  refine ⟨j,limit,?_⟩
  intro n
  induction n with
  | zero => simp [init]
  | succ n ih =>
    intro i
    by_contra! excess
    have hi := ih i
    have hs := step n i
    have eq : count n i = j := by omega
    have unable := waits n i (by omega) (by rw [eq, bad i (Finset.mem_univ i)]; exact pos i)
    exact (Nat.not_lt_of_ge (ih (neighbour i))) (eq ▸ unable)

-- If the loop keeps moving, its period can use at most half the product space.
theorem one_bit {ι : Type} [Fintype ι] (q k x : ι → ℕ) (neighbour : ι → ι)
    (hk : ∀ i, k i < q i) (pos : ∀ i, 0 < k i)
    (hx : ∀ i, x i < q i) (hc : ∀ i, (q i).Coprime (k i))
    (count : ℕ → ι → ℕ) (init : ∀ i, count 0 i = 0)
    (step : ∀ n i, count (n+1) i ≤ count n i + 1)
    (waits : ∀ n i, count n i < count (n+1) i →
      state (q i) (k i) (x i) (count n i) < k i → count n i < count n (neighbour i))
    (live : ∀ j, ∃ n i, j < count n i)
    (P : ℕ) (least : ∀ m : ℕ, 0 < m → (∀ i, q i ∣ m) → P ≤ m) :
    2 * P ≤ ∏ i, q i := by
  classical
  have no : ¬Set.Pairwise (↑(Finset.univ : Finset ι) : Set ι) (Nat.Coprime on q) := by
    intro pp
    obtain ⟨j,_,stop⟩ := loop_barrier q k x neighbour hk pos hx hc pp count init step waits
    obtain ⟨n,i,more⟩ := live j
    exact (Nat.not_lt_of_ge (stop n i)) more
  unfold Set.Pairwise at no
  push Not at no
  obtain ⟨i,_,j,_,ne,bad⟩ := no
  let d := Nat.gcd (q i) (q j)
  have hq (l : ι) : 0 < q l := Nat.zero_lt_of_lt (hk l)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (hq i)
  have nd : d ≠ 1 := bad
  have two : 2 ≤ d := by omega
  obtain ⟨a,ha⟩ : d ∣ q i := Nat.gcd_dvd_left _ _
  have ap : 0 < a := Nat.pos_of_ne_zero (by
    intro z
    have := hq i
    rw [ha, z, Nat.mul_zero] at this
    omega)
  let t := (Finset.univ : Finset ι).erase i
  have other (l : ι) (h : l ≠ i) : q l ∣ ∏ v ∈ t, q v :=
    Finset.dvd_prod_of_mem q (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
  have dd : d ∣ ∏ v ∈ t, q v := dvd_trans (Nat.gcd_dvd_right _ _) (other j ne.symm)
  have positive (s : Finset ι) : 0 < ∏ v ∈ s, q v := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert v s hv ih =>
      rw [Finset.prod_insert hv]
      exact Nat.mul_pos (hq v) ih
  have upper : P ≤ a * ∏ v ∈ t, q v := by
    apply least _ (Nat.mul_pos ap (positive t))
    intro l
    by_cases e : l = i
    · rw [e, ha, Nat.mul_comm d a]
      exact Nat.mul_dvd_mul_left a dd
    · exact dvd_mul_of_dvd_right (other l e) a
  calc
    _ ≤ d * (a * ∏ v ∈ t, q v) := Nat.mul_le_mul two upper
    _ = ∏ v, q v := by
      rw [← Nat.mul_assoc, ← ha]
      exact Finset.mul_prod_erase _ q (Finset.mem_univ i)

theorem mixed_parity (q k : ℕ) (h : 2 < q) (hk : 0 < k) (hl : k < q) :
    ∃ x y : ℕ, x < k ∧ k ≤ y ∧ y < q ∧ x % 2 = y % 2 := by
  by_cases g : k = 1
  · exact ⟨0,2,by omega⟩
  · exact ⟨k-2,k,by omega⟩

theorem opposite_two (n : ℕ) :
    state 2 1 0 n + state 2 1 1 n = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [state,state]
    unfold next
    split_ifs <;> omega

-- Three equal workloads (3,1). At layer n, zero remaining on the left
-- forces the right endpoint to lead. Check the orientations for a period.
def clash (a b c : Fin 3) (n : ℕ) : Bool :=
  let right := fun v : Fin 3 => state 3 1 v.val n == 0
  (right a == right b) && (right b == right c)

def clears (a b c : Fin 3) : Bool :=
  !(clash a b c 0 || clash a b c 1 || clash a b c 2)

def fibre (r a b : Fin 3) : List (Fin 3) :=
  (List.finRange 3).filter (fun c => (a.val+b.val+c.val)%3 == r.val)

def working (r : Fin 3) : ℕ :=
  ((List.finRange 3).flatMap fun a =>
    (List.finRange 3).flatMap fun b => (fibre r a b).filter (clears a b)).length

theorem one_completion : ∀ r a b : Fin 3, (fibre r a b).length = 1 := by decide

theorem triangle : ∀ a b c : Fin 3,
    clears a b c = true ↔ a ≠ b ∧ b ≠ c ∧ c ≠ a := by decide

theorem third_order : working 0 = 6 ∧ working 1 = 0 ∧ working 2 = 0 := by decide

end KitLoad
