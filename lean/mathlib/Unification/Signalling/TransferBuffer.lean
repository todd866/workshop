import Unification.Signalling.TransferCapital

/-! Three sign readers draw on a common account. -/
namespace Unification.Signalling.TransferBuffer
open Lean.Grind Std
open TransferCapital

-- Lexicographic masses 000 through 111. Every two-bit cell has mass 1/4.
theorem law (a b c d e f g h : Rat)
    (xy : a+b=1/4 ∧ c+d=1/4 ∧ e+f=1/4 ∧ g+h=1/4)
    (xz : a+c=1/4 ∧ b+d=1/4 ∧ e+g=1/4 ∧ f+h=1/4)
    (yz : a+e=1/4 ∧ b+f=1/4 ∧ c+g=1/4 ∧ d+h=1/4) :
    d=a ∧ f=a ∧ g=a ∧ b=1/4-a ∧ c=b ∧ e=b ∧ h=b ∧
    b+c+e+2*(d+f+g)+3*h=3/2 := by grind

-- Perfect gates pay the common upkeep before positive receipts settle.
def round (cost unit hits : Int) : Pair := ⟨unit*hits-cost,cost⟩

theorem live (xs : List Int) (cost unit cap b : Int)
    (funded : cost ≤ b) (room : b ≤ cap) (price : cost ≤ unit)
    (pos : 0 ≤ unit) (good : ∀ x ∈ xs, 1 ≤ x) :
    ∃ z, run cap b (xs.map (round cost unit)) = some z ∧ b ≤ z ∧ z ≤ cap := by
  induction xs generalizing b with
  | nil => exact ⟨b,rfl,by omega,room⟩
  | cons x xs ih =>
    have hx := good x (by simp)
    have hu : unit ≤ unit*x := by
      have := Int.mul_le_mul_of_nonneg_left hx pos
      simpa using this
    simp only [List.map_cons, run, round, ite_eq_left funded]
    obtain ⟨z,h,l,r⟩ := ih (min cap (b+(unit*x-cost))) (by omega) (by omega)
      (fun y hy => good y (by simp [hy]))
    exact ⟨z,h,by omega,r⟩

theorem outage (n : Nat) (cost unit cap b : Int) (price : 0 < cost) (room : b ≤ cap) (ok : 0 ≤ b)
    (short : b < (n:Int)*cost) :
    run cap b (List.replicate n (round cost unit 0)) = none := by
  induction n generalizing b with
  | zero => simp at short; omega
  | succ n ih =>
    rw [List.replicate_succ,run]
    simp only [round, Int.mul_zero] at ih ⊢
    split
    · apply ih (min cap (b+(0-cost))) (by omega) (by omega)
      rw [Int.natCast_succ, Int.add_mul] at short
      omega
    · rfl

-- At capacity equal to upkeep, a nonpositive signed receipt shuts down.
-- Conditional loss probabilities for one and two positive sources.
def one (e : Rat) := e+(1-e)*(2*e-e*e)
def two (e : Rat) := e*e+2*e*(1-e)*e
def failure (a e : Rat) :=
  a*(1+3*two e)+(1/4-a)*(3*one e+e^3)

theorem slope (a b e : Rat) :
    failure a e - failure b e = (a-b)*(1-e)*(10*e^2-8*e+1) := by
  unfold failure one two
  grind

end Unification.Signalling.TransferBuffer
