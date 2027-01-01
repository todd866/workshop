import Unification.Signalling.EchoAudit

/-! Independent or shared source within each pair. The entries are conditional
weights of a local event or expectations of a local factor in each mode. -/
namespace Unification.Signalling.EchoHiddenGroups
open Lean.Grind Std
variable {R : Type} [CommRing R]

def totals : List (R × R) → R × R
  | [] => (1,0)
  | (x,y) :: xs =>
    let t := totals xs
    (x*t.1+y*t.2, x*t.2+y*t.1)

theorem contrast (xs : List (R × R)) :
    (totals xs).1 - (totals xs).2 =
      (xs.map fun z => z.1-z.2).prod := by
  induction xs with
  | nil => simp [totals]; grind
  | cons z xs ih =>
    rcases z with ⟨x,y⟩
    simp only [totals, List.map_cons, List.prod_cons]
    grind

theorem missing (xs : List (R × R)) (h : ∃ x, (x,x) ∈ xs) :
    (totals xs).1 = (totals xs).2 := by
  induction xs with
  | nil => simp at h
  | cons z xs ih =>
    rcases z with ⟨p,q⟩
    obtain ⟨x,hx⟩ := h
    simp only [List.mem_cons] at hx
    simp only [totals]
    rcases hx with hx | hx
    · grind
    · have e := ih ⟨x,hx⟩
      grind

theorem oddSignal (t : R) (m : Nat) :
    let z := totals (List.replicate m (t^2, (1 : R)))
    z.1-z.2 = (t^2-1)^m := by
  induction m with
  | zero => simp [totals]; grind
  | succ m ih =>
    simp only [List.replicate_succ, totals]
    grind

end Unification.Signalling.EchoHiddenGroups
#print axioms Unification.Signalling.EchoHiddenGroups.missing
#print axioms Unification.Signalling.EchoHiddenGroups.oddSignal
