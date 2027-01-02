import Unification.Signalling.TransferForaging

namespace Unification.Signalling.TransferSolvency

/-- Weighted integer sum `∑_{o ∈ os} w o * f o`. -/
def weightedSum {O : Type} : List O → (O → Int) → (O → Int) → Int
  | [], _, _ => 0
  | o :: os, w, f => w o * f o + weightedSum os w f

private theorem mul_le_mul_left_nonneg {w a b : Int} (hw : 0 ≤ w) (hab : a ≤ b) :
    w * a ≤ w * b := by
  have h : 0 ≤ w * (b - a) := Int.mul_nonneg hw (by omega)
  have heq : w * (b - a) = w * b - w * a := by grind
  omega

theorem weightedSum_le {O : Type} (os : List O) (w f g : O → Int)
    (hw : ∀ o ∈ os, 0 ≤ w o) (hfg : ∀ o ∈ os, f o ≤ g o) :
    weightedSum os w f ≤ weightedSum os w g := by
  induction os with
  | nil => exact Int.le_refl 0
  | cons o os ih =>
    simp only [weightedSum]
    have hmul : w o * f o ≤ w o * g o :=
      mul_le_mul_left_nonneg (hw o (by simp)) (hfg o (by simp))
    have htail : weightedSum os w f ≤ weightedSum os w g :=
      ih (fun x hx => hw x (by simp [hx])) (fun x hx => hfg x (by simp [hx]))
    omega

theorem weightedSum_congr {O : Type} (os : List O) (w f g : O → Int)
    (hfg : ∀ o ∈ os, f o = g o) :
    weightedSum os w f = weightedSum os w g := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    simp only [weightedSum]
    rw [hfg o (by simp), ih (fun x hx => hfg x (by simp [hx]))]

/-- Finite-horizon reserve-state MDP with integer weights scaled by denominator `D`. -/
structure ReserveMDP (S A O : Type) where
  D : Int
  feasible : S → A → Prop
  reward : S → A → Int
  outcomes : List O
  weight : S → A → O → Int
  next : S → A → O → S
  terminal : S → Int
  weight_nonneg : ∀ s a, ∀ o ∈ outcomes, 0 ≤ weight s a o

/-- One-step Bellman backup of a `D^t`-scaled continuation table `U`, yielding a `D^(t+1)`-scaled value. -/
def backup {S A O : Type} (M : ReserveMDP S A O) (U : S → Int) (t : Nat) (s : S) (a : A) : Int :=
  M.reward s a * M.D ^ (t + 1) +
    weightedSum M.outcomes (M.weight s a) (fun o => U (M.next s a o))

theorem backup_mono {S A O : Type} (M : ReserveMDP S A O)
    {U W : S → Int} (hUW : ∀ s', U s' ≤ W s') (t : Nat) (s : S) (a : A) :
    backup M U t s a ≤ backup M W t s a := by
  unfold backup
  have hsum :
      weightedSum M.outcomes (M.weight s a) (fun o => U (M.next s a o)) ≤
      weightedSum M.outcomes (M.weight s a) (fun o => W (M.next s a o)) :=
    weightedSum_le M.outcomes (M.weight s a)
      (fun o => U (M.next s a o)) (fun o => W (M.next s a o))
      (M.weight_nonneg s a) (fun o _ => hUW (M.next s a o))
  omega

theorem backup_congr {S A O : Type} (M : ReserveMDP S A O)
    {U W : S → Int} (hUW : ∀ s', U s' = W s') (t : Nat) (s : S) (a : A) :
    backup M U t s a = backup M W t s a := by
  unfold backup
  rw [weightedSum_congr M.outcomes (M.weight s a)
    (fun o => U (M.next s a o)) (fun o => W (M.next s a o))
    (fun o _ => hUW (M.next s a o))]

/-- Time/state policy value at remaining horizon `t`, scaled by `D^t`.
At horizon `t + 1`, the policy chooses action `π t s`. -/
def policyVal {S A O : Type} (M : ReserveMDP S A O) (π : Nat → S → A) : Nat → S → Int
  | 0, s => M.terminal s
  | t + 1, s => backup M (policyVal M π t) t s (π t s)

/-- Feasibility of a time/state policy `π` over horizons `0, …, H - 1`. -/
def FeasiblePolicy {S A O : Type} (M : ReserveMDP S A O) (H : Nat) (π : Nat → S → A) : Prop :=
  ∀ t, t < H → ∀ s, M.feasible s (π t s)

theorem bellman_upper_bound {S A O : Type} (M : ReserveMDP S A O)
    (H : Nat) (V : Nat → S → Int)
    (h0 : ∀ s, M.terminal s ≤ V 0 s)
    (hstep : ∀ t, t < H → ∀ s a, M.feasible s a → backup M (V t) t s a ≤ V (t + 1) s)
    (π : Nat → S → A) (hπ : FeasiblePolicy M H π) :
    ∀ t, t ≤ H → ∀ s, policyVal M π t s ≤ V t s := by
  intro t
  induction t with
  | zero =>
    intro _ s
    exact h0 s
  | succ t ih =>
    intro ht s
    have htlt : t < H := by omega
    have htle : t ≤ H := by omega
    have hmono : backup M (policyVal M π t) t s (π t s) ≤ backup M (V t) t s (π t s) :=
      backup_mono M (ih htle) t s (π t s)
    have hbell : backup M (V t) t s (π t s) ≤ V (t + 1) s :=
      hstep t htlt s (π t s) (hπ t htlt s)
    simp only [policyVal]
    omega

theorem bellman_attained {S A O : Type} (M : ReserveMDP S A O)
    (H : Nat) (V : Nat → S → Int) (πStar : Nat → S → A)
    (h0 : ∀ s, M.terminal s = V 0 s)
    (heq : ∀ t, t < H → ∀ s, backup M (V t) t s (πStar t s) = V (t + 1) s) :
    ∀ t, t ≤ H → ∀ s, policyVal M πStar t s = V t s := by
  intro t
  induction t with
  | zero =>
    intro _ s
    exact h0 s
  | succ t ih =>
    intro ht s
    have htlt : t < H := by omega
    have htle : t ≤ H := by omega
    simp only [policyVal]
    rw [backup_congr M (ih htle) t s (πStar t s)]
    exact heq t htlt s

/-- Finite-horizon Bellman verification lemma: a `D^t`-scaled table `V` satisfying the
Bellman upper inequalities for all feasible actions and attained by a feasible policy `πStar`
bounds every feasible time/state policy and equals the value of `πStar`. -/
theorem bellman_verification {S A O : Type} (M : ReserveMDP S A O)
    (H : Nat) (V : Nat → S → Int) (πStar : Nat → S → A)
    (h0 : ∀ s, M.terminal s = V 0 s)
    (hstep : ∀ t, t < H → ∀ s a, M.feasible s a → backup M (V t) t s a ≤ V (t + 1) s)
    (hfeasStar : FeasiblePolicy M H πStar)
    (heq : ∀ t, t < H → ∀ s, backup M (V t) t s (πStar t s) = V (t + 1) s) :
    FeasiblePolicy M H πStar ∧
    (∀ π, FeasiblePolicy M H π → ∀ t, t ≤ H → ∀ s, policyVal M π t s ≤ V t s) ∧
    (∀ t, t ≤ H → ∀ s, policyVal M πStar t s = V t s) ∧
    (∀ π, FeasiblePolicy M H π → ∀ t, t ≤ H → ∀ s, policyVal M π t s ≤ policyVal M πStar t s) := by
  have hbound : ∀ π, FeasiblePolicy M H π → ∀ t, t ≤ H → ∀ s, policyVal M π t s ≤ V t s :=
    fun π hπ =>
      bellman_upper_bound M H V (fun s => by rw [h0 s]; exact Int.le_refl _) hstep π hπ
  have hatt : ∀ t, t ≤ H → ∀ s, policyVal M πStar t s = V t s :=
    bellman_attained M H V πStar h0 heq
  refine ⟨hfeasStar, hbound, hatt, fun π hπ t ht s => ?_⟩
  rw [hatt t ht s]
  exact hbound π hπ t ht s

end Unification.Signalling.TransferSolvency
