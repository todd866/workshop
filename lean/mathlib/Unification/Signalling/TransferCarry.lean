import Unification.Signalling.TransferGate

/-! Two known bills on one reserve. Compare doubled expected counts. -/
namespace Unification.Signalling.TransferCarry
open TransferRation

def wins (b a k x y : Nat) : Prop :=
  let read := serve (b-k+a) [x,y] + serve (b-k) [x,y]
  2 * serve b [x,y] < read ∧
    serve (b+a) [x,y] + serve (b-a) [x,y] < read

theorem bands (b a k x y : Nat) (fee : k ≤ b) :
    wins b a k x y ↔
    b-a < min x y ∧ min x y ≤ b-k ∧ b < x+y ∧ x+y ≤ b-k+a := by
  unfold wins
  simp only [pair, fits]
  grind

theorem possible (b a k : Nat) (fee : k ≤ b) :
    (∃ x y, wins b a k x y) ↔
    b-a+1 ≤ b-k ∧ 2*(b-a+1) ≤ b-k+a := by
  constructor
  · rintro ⟨x,y,h⟩
    rw [bands b a k x y fee] at h
    grind
  · rintro ⟨h₁,h₂⟩
    refine ⟨b-a+1,max (b-a+1) (b+1-(b-a+1)),?_⟩
    rw [bands b a k _ _ fee]
    grind

theorem threshold (b a k : Nat) (fee : k ≤ b) (size : a ≤ b) :
    (∃ x y, wins b a k x y) ↔ k < a ∧ b+k+2 ≤ 3*a := by
  rw [possible b a k fee]
  grind

theorem scores (b a k x y : Nat) (fee : k ≤ b) (h : wins b a k x y) :
    serve (b-a) [x,y] = 0 ∧ serve b [x,y] = 1 ∧ serve (b+a) [x,y] = 2 ∧
    serve (b-k-a) [x,y] = 0 ∧ serve (b-k) [x,y] = 1 ∧ serve (b-k+a) [x,y] = 2 := by
  rw [bands b a k x y fee] at h
  simp only [pair, fits]
  grind

-- For the two possible second bills, these triples are unchanged by
-- the one-credit fee. Each row lists withdrawal, closing and inflow.
theorem rows (t : Nat) (h : t = 35 ∨ t = 36) :
    (serve (t-12) [30,12], serve t [30,12], serve (t+12) [30,12]) = (1,1,2) ∧
    (serve (t-12) [30,30], serve t [30,30], serve (t+12) [30,30]) = (0,1,1) := by
  rcases h with h | h <;> subst t <;> decide

theorem hidden (p e : Rat) :
    let read := (1-e)*(1+p) + e*p + 1
    (2 < read ∧ (1+p)+p < read) ↔ e < p ∧ p < 1-e := by
  grind

end Unification.Signalling.TransferCarry
