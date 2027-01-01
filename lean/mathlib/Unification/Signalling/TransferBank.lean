import Unification.Signalling.TransferRenewal

/-! Storage and scheduling for a reader that repairs before continuing. -/
namespace Unification.Signalling.TransferBank

-- D n counts repairs needed through observation n. W includes spent credits.
structure State where
  n : Nat
  W : Nat

def Ahead (x y : State) := y.n ≤ x.n ∧ y.W ≤ x.W

def step (D : Nat → Nat) (b a : Nat) (x : State) : State :=
  let m := if D (x.n+1) ≤ x.W+a then x.n+1 else x.n
  ⟨m, min (x.W+a) (D m+b)⟩

-- Other schedules may wait even when they could proceed, or discard surplus.
def Legal (D : Nat → Nat) (b a : Nat) (x y : State) :=
  x.n ≤ y.n ∧ y.n ≤ x.n+1 ∧ D y.n ≤ y.W ∧ y.W ≤ x.W+a ∧ y.W ≤ D y.n+b

theorem feasible {D : Nat → Nat} {b a : Nat} {x : State} (h : D x.n ≤ x.W) :
    Legal D b a x (step D b a x) := by
  unfold Legal step
  dsimp
  split <;> simp <;> omega

theorem advance {D : Nat → Nat} (mono : ∀ i j, i ≤ j → D i ≤ D j)
    {b c a : Nat} (cap : c ≤ b) {x y z : State}
    (h : Ahead x y) (l : Legal D c a y z) : Ahead (step D b a x) z := by
  have hn : z.n ≤ (step D b a x).n := by
    unfold Ahead at h
    unfold Legal at l
    unfold step
    dsimp
    split
    · omega
    · by_cases bad : z.n ≤ x.n
      · exact bad
      have eq : z.n = x.n+1 := by omega
      rw [eq] at l
      omega
  have hd := mono _ _ hn
  refine ⟨hn, ?_⟩
  unfold Ahead at h
  unfold Legal at l
  change z.W ≤ min (x.W+a) (D (step D b a x).n+b)
  omega

theorem everyDeadline {D : Nat → Nat} (mono : ∀ i j, i ≤ j → D i ≤ D j)
    {b c : Nat} (cap : c ≤ b) (a : Nat → Nat) (x y : Nat → State)
    (start : Ahead (x 0) (y 0))
    (run : ∀ t, x (t+1) = step D b (a t) (x t))
    (other : ∀ t, Legal D c (a t) (y t) (y (t+1))) (t : Nat) :
    Ahead (x t) (y t) := by
  induction t with
  | zero => exact start
  | succ t ih => rw [run]; exact advance mono cap ih (other t)

-- Full speed, empty initial bank. W is the least of the supply bounds
-- from the start and from each possible last overflow.
def bound (A D : Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => min (bound A D b t + A (t+1) - A t) (D (t+1)+b)

theorem enough (A D : Nat → Nat) (b : Nat) (inc : ∀ i j, i ≤ j → A i ≤ A j)
    (zero : A 0 = 0) (t q : Nat) :
    q ≤ bound A D b t ↔ q ≤ A t ∧
      ∀ i, 0 < i → i ≤ t → q + A i ≤ D i + b + A t := by
  induction t generalizing q with
  | zero => simp [bound, zero]; intros; omega
  | succ t ih =>
    rw [bound]
    have hi := inc t (t+1) (by omega)
    have prev := ih (q + A t - A (t+1))
    constructor
    · intro h
      obtain ⟨u,v⟩ := prev.mp (by omega)
      refine ⟨by omega, fun i pos le => ?_⟩
      by_cases eq : i = t+1
      · subst i; omega
      · have := v i pos (by omega)
        omega
    · rintro ⟨u,v⟩
      have last := v (t+1) (by omega) (by omega)
      have p := prev.mpr ⟨by omega, fun i pos le => by
        have := v i pos (by omega)
        have := inc i t le
        omega⟩
      omega

theorem fullSpeed (A D : Nat → Nat) (b : Nat) (inc : ∀ i j, i ≤ j → A i ≤ A j)
    (zero : A 0 = 0) (start : D 0 = 0) (x : Nat → State) (init : x 0 = ⟨0,0⟩)
    (run : ∀ t, x (t+1) = step D b (A (t+1) - A t) (x t)) (T : Nat) :
    (∀ t, t ≤ T → (x t).n = t) ↔
    ∀ t, t ≤ T → D t ≤ A t ∧
      ∀ i, 0 < i → i ≤ t → D t + A i ≤ D i + b + A t := by
  have aux (t : Nat) (ht : t ≤ T) (h : ∀ k, k ≤ T → (x k).n = k) :
      (x t).W = bound A D b t ∧ D t ≤ (x t).W := by
    induction t with
    | zero => simp [init, bound, start]
    | succ t ih =>
      have p := ih (by omega)
      have hn := h (t+1) ht
      have pre := h t (by omega)
      have ha := inc t (t+1) (by omega)
      rw [run] at hn ⊢
      unfold step at hn ⊢
      rw [bound]
      simp only [pre] at hn ⊢
      split at hn <;> rename_i hc
      · simp only [ite_eq_left hc]; omega
      · omega
  constructor
  · intro h t ht
    apply (enough A D b inc zero t (D t)).mp
    have := aux t ht h
    omega
  · intro h t ht
    suffices (x t).n = t ∧ (x t).W = bound A D b t from this.1
    induction t with
    | zero => simp [init, bound]
    | succ t ih =>
      obtain ⟨hn,hw⟩ := ih (by omega)
      have ok := (enough A D b inc zero (t+1) (D (t+1))).mpr (h _ ht)
      have ha := inc t (t+1) (by omega)
      rw [bound] at ok
      rw [run, bound]
      have eq : bound A D b t + (A (t+1) - A t) = bound A D b t + A (t+1) - A t := by omega
      simp [step, hn, hw, eq, show D (t+1) ≤ bound A D b t + A (t+1) - A t by omega]

end Unification.Signalling.TransferBank
