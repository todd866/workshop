import Unification.Signalling.TransferCopies

namespace Unification.Signalling.TransferSlots


/-- Outcome of probing one slot. -/
inductive Slot where
  | empty
  | full
  deriving DecidableEq

/-- Total number of slots in the population. -/
def totalSlots : Nat := 6

/-- Valid stock level `x ∈ {2, …, 6}`. -/
def ValidStock (x : Nat) : Prop :=
  2 ≤ x ∧ x ≤ totalSlots

theorem validStock_two : ValidStock 2 :=
  ⟨by omega, by unfold totalSlots; omega⟩

theorem validStock_three : ValidStock 3 :=
  ⟨by omega, by unfold totalSlots; omega⟩

/-- Number of full slots observed in `obs`. -/
def countFull : List Slot → Nat
  | [] => 0
  | .full :: rest => countFull rest + 1
  | .empty :: rest => countFull rest

/-- Number of empty slots observed in `obs`. -/
def countEmpty : List Slot → Nat
  | [] => 0
  | .full :: rest => countEmpty rest
  | .empty :: rest => countEmpty rest + 1

theorem countFull_add_countEmpty (obs : List Slot) :
    countFull obs + countEmpty obs = obs.length := by
  induction obs with
  | nil => rfl
  | cons s rest ih =>
    cases s <;> simp only [countFull, countEmpty, List.length_cons] <;> omega

def Feasible (x : Nat) (obs : List Slot) : Prop :=
  countFull obs ≤ x ∧ countEmpty obs ≤ totalSlots - x

theorem feasible_three_of_countEmpty_le_three {obs : List Slot}
    (h2 : Feasible 2 obs) (he : countEmpty obs ≤ 3) :
    Feasible 3 obs := by
  rcases h2 with ⟨hf, _⟩
  unfold Feasible totalSlots
  exact ⟨by omega, by omega⟩


/-- At any terminal history, a refusal possible at two and impossible at three
requires seeing all four empty slots. -/
theorem refusal_certificate (obs : List Slot) (h : Feasible 2 obs) :
    ¬ Feasible 3 obs ↔ countEmpty obs = 4 := by
  have h3 := feasible_three_of_countEmpty_le_three h
  unfold Feasible totalSlots at *
  omega

theorem refusal_depth (obs : List Slot) (h : Feasible 2 obs)
    (h3 : ¬ Feasible 3 obs) : 4 ≤ obs.length := by
  have := (refusal_certificate obs h).mp h3
  have := countFull_add_countEmpty obs
  omega

theorem ambiguous (obs : List Slot) :
    Feasible 2 obs ∧ Feasible 3 obs ↔ countFull obs ≤ 2 ∧ countEmpty obs ≤ 3 := by
  unfold Feasible totalSlots
  omega

theorem empty_witness (x : Nat) (hx : ValidStock x) :
    Feasible x [.empty, .empty, .empty, .empty] ↔ x = 2 := by
  simp only [Feasible, countEmpty, countFull, totalSlots]
  unfold ValidStock totalSlots at hx
  omega

/-- Costs are weighted by the probability of reaching the prefix.
All terms use a common positive denominator. -/
inductive Plan where
  | share
  | refuse
  | probe (empty full : Plan)

def loss (share refuse probe : List Slot → Int) (s : List Slot) : Plan → Int
  | .share => share s
  | .refuse => refuse s
  | .probe a b => probe s + loss share refuse probe (.empty :: s) a +
      loss share refuse probe (.full :: s) b

/-- Local inequalities certify a global lower bound even for policies
that distinguish different orders of the same counts. -/
theorem lower_bound (share refuse probe bound : List Slot → Int)
    (hs : ∀ s, bound s ≤ share s) (hr : ∀ s, bound s ≤ refuse s)
    (hp : ∀ s, bound s ≤ probe s + bound (.empty :: s) + bound (.full :: s))
    (s : List Slot) (p : Plan) : bound s ≤ loss share refuse probe s p := by
  induction p generalizing s with
  | share => exact hs s
  | refuse => exact hr s
  | probe a b ia ib =>
    have := hp s
    have := ia (.empty :: s)
    have := ib (.full :: s)
    rw [loss]
    omega

end Unification.Signalling.TransferSlots
