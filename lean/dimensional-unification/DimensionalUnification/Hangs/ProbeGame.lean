import DimensionalUnification.Core.Heat
import DimensionalUnification.Hangs.PrimePocket

/-!
# Two parts of one whole, each trying to read the other

Two intelligences are parts of the prime whole. Each has some fresh modes. It can hide relations in them, or use them to probe the other. There is no
clock: a question may depend on the answers before it, and that order is all there is. `UnclockedContest` has the probes and leaves the payoffs and the
best choice of probes open. This file settles both for the contest below.

> "you want to find out what's inside it without giving away what's inside of you" (Ian, 22 December 2026, premise 31)

## Theorems

* `look_shows`: a probe is a swap. The prober's fresh mode takes the relation, and the relation takes what the fresh mode had. **To look with a mode is
  to show it**, so a mode can hide or look and not both.
* `next_probe`: a probe spoils nothing for the next one, since the prober can work out what it changed.
* `can_read_iff`: hidden modes can be read exactly when there are as many questions as modes. With one fewer, infinitely many readings are left
  (`unread`), **however cleverly each question is chosen**. With enough, one is left (`read`).
* `unread_by_swaps`: the same limit holds for real probes, which are swaps and disturb what they read.
* `wins_iff`, `otherwise`: a side wins when it reads the other and isn't read. With a lead of `d` modes, it wins exactly when it looks with at least as
  many modes as the other hides, and with fewer than `d` more. Look with fewer, and neither is read. Look with more, and both are.
* `value`: **with `N + d` modes against `N`, the larger wins with chance `1 / (⌊N / d⌋ + 1)`**, whatever the other does, and no better.
* `safe_iff`: any lead at all is enough never to be read. `sure_iff`: to be sure of winning takes more than twice the other's modes.
* `smaller_never_wins`, `equals`: the smaller side never wins outright. Between equals, either both are read or neither is.
* `many_iff`: several rivals who don't share their answers are easier to beat than the same rivals joined.
* `joined`: two equals that join beat a third half the time. With one more mode they always do.

* `piecemeal_value`: if each mode read counted by itself, both sides would do best to hide nothing, and **a lead would be worth nothing, whatever its
  size**. So size tells only because a pattern can be joint, with no part of it worth anything alone (`ModeGame.joint_bid`).

## Assumed

* A side knows which modes the other hides in. That helps the one who looks, so `unread` is stronger for it, and `read` needs it.
* Each probe uses up a fresh mode (`Hysteresis.reused_mode_fails`). A side that pays to reset a mode can use it again, and then `N` counts the resets too.
* Each side settles its split without knowing the other's. Winning is all or nothing, as it is when what is hidden is joint.

## Readings

* So what decides a contest between intelligences is how many unread modes each has, and then the lead. A small lead is nearly always a stand-off.
* This is a second reason why a large pocket competes better, apart from `FixedPrice`.

## Not shown

* A contest between all or nothing and `piecemeal`, where a part is worth something and the whole more. Or one in which the rivals of `many_iff` also
  read each other.
* How a side finds out which modes the other hides in.

## Sources

The value of a game between mixed choices is von Neumann's (1928). The nearest contest we found is Colonel Richard's game (Grometstein and Shoham 1989),
where one side splits its force between blinding the other and striking it. Its payoff is different and one-sided. A short search found no earlier
statement of this one.
-/

namespace DimensionalUnification.ProbeGame

open Finsupp DimensionalUnification.S0 DimensionalUnification.Whole DimensionalUnification.Hysteresis
open scoped BigOperators

noncomputable section

/-! ## 1. To look is to show -/

/-- **A probe is a swap.** The prober's fresh mode takes the relation, and the relation takes what the fresh mode had. -/
theorem look_shows (L : Lock) (θ : State) : L.act θ L.r = relPhase θ L.k ∧ relPhase (L.act θ) L.k = θ L.r := ⟨L.holds θ, L.held θ⟩

/-- **A probe spoils nothing for the next one.** It moves any other relation by an amount that the prober can work out from its own mode. -/
theorem next_probe (L : Lock) {m : Relation} (hm : m L.r = 0) (θ : State) :
    relPhase (L.act θ) m = relPhase θ m - m L.q • (L.act θ L.r - θ L.r) := by
  rw [L.relPhase_act, hm, zero_sub, neg_smul, ← sub_eq_add_neg, L.holds, Lock.off]

/-! ## 2. What it takes to read -/

/-- The answers so far. Each question may depend on every answer before it. -/
def answers (ask : List ModePhase → Relation) (θ : State) : ℕ → List ModePhase
  | 0 => []
  | n + 1 => answers ask θ n ++ [relPhase θ (ask (answers ask θ n))]

theorem answers_length (ask : List ModePhase → Relation) (θ : State) (n : ℕ) : (answers ask θ n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [answers, ih]

theorem answers_eq_iff (ask : List ModePhase → Relation) (θ φ : State) (n : ℕ) : answers ask φ n = answers ask θ n ↔
    ∀ j < n, relPhase φ (ask (answers ask θ j)) = relPhase θ (ask (answers ask θ j)) := by
  induction n with
  | zero => simp [answers]
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := List.append_inj h (by simp [answers_length])
      rw [h1] at h2
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact ih.1 h1 j hj
      · simpa using h2
    · intro h
      have h1 := ih.2 fun j hj => h j (by omega)
      rw [answers, answers, h1, h n (by omega)]

/-- What the hidden modes `H` could be, after `r` questions, to a rival who knows the other modes in `S`. -/
def openAfter (ask : List ModePhase → Relation) (r : ℕ) (S H : Finset Nat.Primes) (θ : State) : Set (H → ModePhase) :=
  {x | ∃ φ : State, (∀ p ∈ S, p ∉ H → φ p = θ p) ∧ answers ask φ r = answers ask θ r ∧ ∀ p : H, φ p = x p}

/-- **Fewer questions than hidden modes never read them**, however cleverly each is chosen from the answers before it. -/
theorem unread (ask : List ModePhase → Relation) {r : ℕ} (S : Finset Nat.Primes) {H : Finset Nat.Primes} (hr : r < H.card) (θ : State) :
    (openAfter ask r S H θ).Infinite := by
  refine (PrimePocket.too_few (fun j : Fin r => ask (answers ask θ j)) S hr θ).mono ?_
  rintro x ⟨φ, h1, h2, h3⟩
  exact ⟨φ, h1, (answers_eq_iff ask θ φ r).2 fun j hj => h2 ⟨j, hj⟩, h3⟩

/-- **As many questions as hidden modes do**, and leave one reading. -/
theorem read {H : Finset Nat.Primes} {r : ℕ} (hr : H.card ≤ r) : ∃ ask : List ModePhase → Relation, ∀ (S : Finset Nat.Primes) (θ : State),
    openAfter ask r S H θ = {fun p : H => θ p} := by
  let e := H.equivFin
  refine ⟨fun l => if h : l.length < H.card then single (e.symm ⟨l.length, h⟩ : Nat.Primes) 1 else 0, fun S θ => ?_⟩
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨φ, -, h, hx⟩
    funext p
    rw [← hx p]
    have h1 := (answers_eq_iff _ θ φ r).1 h (e p) ((e p).2.trans_le hr)
    simpa [answers_length, relPhase] using h1
  · rintro rfl
    exact ⟨θ, fun _ _ _ => rfl, rfl, fun _ => rfl⟩

/-- A run of real probes: the whole as they leave it, and the answers. Each lock may depend on every answer before it. -/
def swaps (look : List ModePhase → Lock) (θ : State) : ℕ → State × List ModePhase
  | 0 => (θ, [])
  | n + 1 => ((look (swaps look θ n).2).act (swaps look θ n).1, (swaps look θ n).2 ++ [relPhase (swaps look θ n).1 (look (swaps look θ n).2).k])

/-- Two starts that agree on the prober's modes `F` and on the relations it asks for give the same run of answers. -/
theorem swaps_same {look : List ModePhase → Lock} {F : Finset Nat.Primes} (hr : ∀ l, (look l).r ∈ F) (hk : ∀ l, ∀ p ∈ F, (look l).k p = 0)
    {θ φ : State} (hF : ∀ p ∈ F, φ p = θ p) (n : ℕ)
    (h : ∀ j < n, relPhase φ (look (swaps look θ j).2).k = relPhase θ (look (swaps look θ j).2).k) :
    (swaps look φ n).2 = (swaps look θ n).2 ∧ (∀ p ∈ F, (swaps look φ n).1 p = (swaps look θ n).1 p) ∧
      ∀ m : Relation, (∀ p ∈ F, m p = 0) →
        relPhase (swaps look φ n).1 m - relPhase (swaps look θ n).1 m = relPhase φ m - relPhase θ m := by
  induction n with
  | zero => exact ⟨rfl, hF, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun j hj => h j (by omega)
    set L := look (swaps look θ n).2 with hL
    have h4 : relPhase (swaps look φ n).1 L.k = relPhase (swaps look θ n).1 L.k := by
      rw [← sub_eq_zero, h3 _ (hk _), h n (by omega), sub_self]
    have hqF : L.q ∉ F := fun hq => by have := L.moves; rw [hk _ _ hq] at this; simp at this
    simp only [swaps, h1, ← hL]
    refine ⟨by rw [h4], fun p hp => ?_, fun m hm => ?_⟩
    · by_cases hpr : p = L.r
      · rw [hpr, L.holds, L.holds, h4]
      · rw [L.act_other (fun hq => hqF (hq ▸ hp)) hpr, L.act_other (fun hq => hqF (hq ▸ hp)) hpr, h2 p hp]
    · rw [next_probe L (hm _ (hr _)), next_probe L (hm _ (hr _)), L.holds, L.holds, h4, h2 _ (hr _), sub_sub_sub_cancel_right, h3 m hm]

/-- **Nor do real probes.** Each one is a swap with one of the prober's own modes, and may depend on every answer before it. -/
theorem unread_by_swaps {look : List ModePhase → Lock} {F S H : Finset Nat.Primes} (hr : ∀ l, (look l).r ∈ F)
    (hk : ∀ l, ∀ p ∈ F, (look l).k p = 0) (hFS : F ⊆ S) (hFH : Disjoint F H) {r : ℕ} (hrH : r < H.card) (θ : State) :
    {x : H → ModePhase | ∃ φ : State, (∀ p ∈ S, p ∉ H → φ p = θ p) ∧ (swaps look φ r).2 = (swaps look θ r).2 ∧ ∀ p : H, φ p = x p}.Infinite := by
  refine (PrimePocket.too_few (fun j : Fin r => (look (swaps look θ j).2).k) S hrH θ).mono ?_
  rintro x ⟨φ, h1, h2, h3⟩
  exact ⟨φ, h1, (swaps_same hr hk (fun p hp => h1 p (hFS hp) (Finset.disjoint_left.1 hFH hp)) r fun j hj => h2 ⟨j, hj⟩).1, h3⟩

/-- So a set of modes can be read exactly when there are as many questions as modes. -/
theorem can_read_iff (S H : Finset Nat.Primes) (r : ℕ) : (∃ ask : List ModePhase → Relation, ∀ θ, (openAfter ask r S H θ).Finite) ↔ H.card ≤ r := by
  constructor
  · rintro ⟨ask, h⟩
    by_contra hr
    exact unread ask S (not_le.1 hr) 0 (h 0)
  · intro h
    obtain ⟨ask, h1⟩ := read h
    exact ⟨ask, fun θ => by rw [h1 S θ]; exact Set.finite_singleton _⟩

/-! ## 3. The contest -/

/-- One side has `M` fresh modes and looks with `a` of them, so it hides `M - a`. The other has `N` and hides `b`, so it looks with `N - b`.
The first **wins** if it reads the second and isn't read. -/
def Wins (M N a b : ℕ) : Prop := b ≤ a ∧ ¬ M - a ≤ N - b

instance (M N a b : ℕ) : Decidable (Wins M N a b) := by unfold Wins; infer_instance

/-- With a lead of `d` modes, what matters is only how far the looking goes past the hiding. -/
theorem wins_iff {N d a b : ℕ} (ha : a ≤ N + d) (hb : b ≤ N) : Wins (N + d) N a b ↔ b ≤ a ∧ a < b + d := by unfold Wins; omega

/-- If it falls short, neither is read. If it overshoots, both are. -/
theorem otherwise {N d a b : ℕ} (ha : a ≤ N + d) (hb : b ≤ N) :
    (a < b → ¬ b ≤ a ∧ (0 < d → ¬ N + d - a ≤ N - b)) ∧ (b + d ≤ a → b ≤ a ∧ N + d - a ≤ N - b) := by omega

/-- **The smaller side never wins outright.** -/
theorem smaller_never_wins {N d a b : ℕ} (ha : a ≤ N + d) (hb : b ≤ N) : ¬ Wins N (N + d) (N - b) (N + d - a) := by unfold Wins; omega

/-- **Equals never beat each other.** Either both are read or neither is. -/
theorem equals {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) : b ≤ a ↔ N - a ≤ N - b := by omega

/-- **Any lead is enough never to be read.** -/
theorem safe_iff {M N : ℕ} : (∃ a ≤ M, ∀ b ≤ N, ¬ M - a ≤ N - b) ↔ N < M :=
  ⟨fun ⟨a, _, h⟩ => by have := h 0 (Nat.zero_le _); omega, fun h => ⟨0, Nat.zero_le _, fun b _ => by omega⟩⟩

/-- **To be sure of winning takes more than twice the other's modes.** -/
theorem sure_iff {M N : ℕ} : (∃ a ≤ M, ∀ b ≤ N, Wins M N a b) ↔ 2 * N < M := by
  constructor
  · rintro ⟨a, ha, h⟩
    have h1 := h 0 (Nat.zero_le _)
    have h2 := h N le_rfl
    unfold Wins at h1 h2
    omega
  · intro h
    exact ⟨N, by omega, fun b hb => by unfold Wins; omega⟩

/-- **One against many.** Rivals who don't share what they read can all be read for certain, and none of them read in return, by a side with more modes than
all of theirs together and the largest of them again. If they join, `sure_iff` asks for more than twice all of theirs. So joining protects the rivals. -/
theorem many_iff {κ : Type*} [Fintype κ] {M : ℕ} (n : κ → ℕ) (hκ : Nonempty κ) :
    (∃ a : κ → ℕ, ∑ i, a i ≤ M ∧ ∀ b : κ → ℕ, (∀ i, b i ≤ n i) → ∀ i, b i ≤ a i ∧ ¬ M - ∑ j, a j ≤ n i - b i) ↔ ∀ i, ∑ j, n j + n i < M := by
  constructor
  · rintro ⟨a, ha, h⟩ i
    have h1 : ∑ j, n j ≤ ∑ j, a j := Finset.sum_le_sum fun j _ => (h n (fun _ => le_rfl) j).1
    have h2 := (h (fun _ => 0) (fun _ => Nat.zero_le _) i).2
    simp only [Nat.sub_zero, not_le] at h2
    omega
  · intro h
    obtain ⟨i₀⟩ := hκ
    have h0 := h i₀
    refine ⟨n, by omega, fun b hb i => ⟨hb i, ?_⟩⟩
    have := h i
    omega

/-- Put equal weight on each of a list of choices. -/
def among {α : Type*} [Fintype α] [DecidableEq α] {K : ℕ} [NeZero K] (f : Fin K → α) : ProbDist α where
  prob a := ∑ i, if f i = a then 1 / (K : ℝ) else 0
  nonneg a := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp [NeZero.ne K]

theorem among_sum {α : Type*} [Fintype α] [DecidableEq α] {K : ℕ} [NeZero K] (f : Fin K → α) (g : α → ℝ) :
    ∑ a, (among f).prob a * g a = (∑ i, g (f i)) / K := by
  simp only [among, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq Finset.univ (f i)]
  simp [div_eq_inv_mul]

/-- The chance that the first wins, when each side draws its split by chance. -/
def chance (M N : ℕ) (w : ProbDist (Fin (M + 1))) (v : ProbDist (Fin (N + 1))) : ℝ :=
  ∑ a, w.prob a * ∑ b, v.prob b * if Wins M N a b then 1 else 0

/-- **The value of the contest.** With a lead of `d` modes over a side that has `N`, the larger can win with chance `1 / (⌊N / d⌋ + 1)` whatever the
other does, and the other can hold it to that. -/
theorem value (N : ℕ) {d : ℕ} (hd : 0 < d) :
    (∃ w, ∀ v, 1 / ((N / d + 1 : ℕ) : ℝ) ≤ chance (N + d) N w v) ∧ ∃ v, ∀ w, chance (N + d) N w v ≤ 1 / ((N / d + 1 : ℕ) : ℝ) := by
  set K := N / d + 1 with hK
  have hKd : N / d * d ≤ N := Nat.div_mul_le_self N d
  have hK0 : (0 : ℝ) < K := by positivity
  constructor
  · let f : Fin K → Fin (N + d + 1) := fun i => ⟨i * d + d - 1, by
      have : (i : ℕ) * d ≤ N / d * d := Nat.mul_le_mul_right d (by omega)
      omega⟩
    refine ⟨among f, fun v => ?_⟩
    have h1 : ∀ b : Fin (N + 1), 1 ≤ ∑ i : Fin K, if Wins (N + d) N (f i) b then (1 : ℝ) else 0 := by
      intro b
      have hb : (b : ℕ) / d < K := Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      have hw : Wins (N + d) N (f ⟨b / d, hb⟩) b := by
        rw [wins_iff (by omega) (by omega)]
        have e1 := Nat.div_add_mod (b : ℕ) d
        have e2 := Nat.mod_lt (b : ℕ) hd
        rw [mul_comm] at e1
        simp only [f]
        omega
      calc (1 : ℝ) = if Wins (N + d) N (f ⟨b / d, hb⟩) b then (1 : ℝ) else 0 := by simp [hw]
        _ ≤ _ := Finset.single_le_sum (f := fun i : Fin K => if Wins (N + d) N (f i) b then (1 : ℝ) else 0)
          (fun i _ => by positivity) (Finset.mem_univ _)
    rw [chance, among_sum f fun a => ∑ b, v.prob b * if Wins (N + d) N a b then 1 else 0, Finset.sum_comm]
    gcongr
    calc (1 : ℝ) = ∑ b, v.prob b := v.sum_eq_one.symm
      _ ≤ _ := Finset.sum_le_sum fun b _ => by
        rw [← Finset.mul_sum]
        exact le_mul_of_one_le_right (v.nonneg b) (h1 b)
  · let f : Fin K → Fin (N + 1) := fun i => ⟨i * d, by
      have : (i : ℕ) * d ≤ N / d * d := Nat.mul_le_mul_right d (by omega)
      omega⟩
    refine ⟨among f, fun w => ?_⟩
    have h1 : ∀ a : Fin (N + d + 1), ∑ i : Fin K, (if Wins (N + d) N a (f i) then (1 : ℝ) else 0) ≤ 1 := by
      intro a
      rw [Finset.sum_boole]
      have : (Finset.univ.filter fun i : Fin K => Wins (N + d) N a (f i)).card ≤ 1 := by
        refine Finset.card_le_one.2 fun i hi j hj => ?_
        have hi' := (wins_iff (by omega) (Nat.lt_succ_iff.1 (f i).2)).1 (Finset.mem_filter.1 hi).2
        have hj' := (wins_iff (by omega) (Nat.lt_succ_iff.1 (f j).2)).1 (Finset.mem_filter.1 hj).2
        simp only [f] at hi' hj'
        have h3 : (i : ℕ) < j + 1 := lt_of_mul_lt_mul_right (by rw [add_mul]; omega : (i : ℕ) * d < (j + 1) * d) (Nat.zero_le d)
        have h4 : (j : ℕ) < i + 1 := lt_of_mul_lt_mul_right (by rw [add_mul]; omega : (j : ℕ) * d < (i + 1) * d) (Nat.zero_le d)
        exact Fin.ext (by omega)
      exact_mod_cast this
    calc chance (N + d) N w (among f) = ∑ a, w.prob a * ((∑ i, if Wins (N + d) N a (f i) then (1 : ℝ) else 0) / K) :=
          Finset.sum_congr rfl fun a _ => by rw [among_sum f fun b => if Wins (N + d) N a b then (1 : ℝ) else 0]
      _ ≤ ∑ a, w.prob a * (1 / K) := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by gcongr; exact h1 a) (w.nonneg a)
      _ = 1 / K := by rw [← Finset.sum_mul, w.sum_eq_one, one_mul]

/-- What a split is worth if patterns come apart into single modes: the modes of the other's that are read, less one's own that are. -/
def piecemeal (M N a b : ℕ) : ℤ := (min a b : ℕ) - (min (N - b) (M - a) : ℕ)

/-- **If every mode counts by itself, size is worth nothing.** The larger can be sure of not losing by looking with everything, and so can the smaller.
The best for both is to hide nothing, and the value is zero for any two sizes. So a lead is worth something only when what is hidden is joint. -/
theorem piecemeal_value (M N : ℕ) : (∀ b, 0 ≤ piecemeal M N M b) ∧ ∀ a, piecemeal M N a 0 ≤ 0 :=
  ⟨fun b => by simp [piecemeal], fun a => by simp [piecemeal]⟩

/-- **Two equals that join.** Against a third of the same size, each alone never wins. Joined they win half the time, and with one mode more they are
sure to. -/
theorem joined {N : ℕ} (hN : 0 < N) : (∃ w, ∀ v, 1 / 2 ≤ chance (N + N) N w v) ∧ (∃ v, ∀ w, chance (N + N) N w v ≤ 1 / 2) ∧
    ∃ a ≤ 2 * N + 1, ∀ b ≤ N, Wins (2 * N + 1) N a b := by
  have h := value N hN
  rw [Nat.div_self hN] at h
  norm_num at h ⊢
  exact ⟨h.1, h.2, sure_iff.2 (by omega)⟩

end

end DimensionalUnification.ProbeGame

#print axioms DimensionalUnification.ProbeGame.look_shows
#print axioms DimensionalUnification.ProbeGame.next_probe
#print axioms DimensionalUnification.ProbeGame.unread
#print axioms DimensionalUnification.ProbeGame.unread_by_swaps
#print axioms DimensionalUnification.ProbeGame.read
#print axioms DimensionalUnification.ProbeGame.can_read_iff
#print axioms DimensionalUnification.ProbeGame.wins_iff
#print axioms DimensionalUnification.ProbeGame.otherwise
#print axioms DimensionalUnification.ProbeGame.smaller_never_wins
#print axioms DimensionalUnification.ProbeGame.equals
#print axioms DimensionalUnification.ProbeGame.safe_iff
#print axioms DimensionalUnification.ProbeGame.sure_iff
#print axioms DimensionalUnification.ProbeGame.value
#print axioms DimensionalUnification.ProbeGame.many_iff
#print axioms DimensionalUnification.ProbeGame.piecemeal_value
#print axioms DimensionalUnification.ProbeGame.joined
