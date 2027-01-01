import Unification.Signalling.EchoStock

/-! Bounds from two tests of a population at mutation-selection equilibrium. -/
namespace Unification.Signalling.EchoWiring
open Lean.Grind Std

variable {R I : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

-- E averages a test over parents. T evaluates the summed test of their
-- offspring before normalisation. At equilibrium E (T f) = rate * E f.
theorem certificate (E : (I → R) → R) (T : (I → R) → I → R)
    (rate lower scale penalty : R) (core h inside outside : I → R)
    (mono : ∀ f g, (∀ i, f i ≤ g i) → E f ≤ E g)
    (linear : ∀ a b f g, E (fun i => a*f i-b*g i) = a*E f-b*E g)
    (stationary : ∀ f, E (T f) = rate*E f)
    (present : 0 < E core) (nonneg : 0 ≤ E h)
    (retain : ∀ i, lower*core i ≤ T core i)
    (columns : ∀ i, scale*outside i-penalty*inside i ≤ lower*h i-1*T h i) :
    lower ≤ rate ∧ scale*(E outside+E inside) ≤ (scale+penalty)*E inside := by
  have a := mono (fun i => lower*core i-0*core i) (T core) (by
    intro i
    have := retain i
    grind)
  rw [linear, stationary] at a
  have lb : lower ≤ rate := by
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos (show 0 < lower-rate by grind) present
    grind
  have b := mono _ _ columns
  rw [linear, linear, stationary] at b
  have hn : 0 ≤ (rate-lower)*E h := by
    have := OrderedRing.mul_nonneg (show 0 ≤ rate-lower by grind) nonneg
    exact this
  exact ⟨lb, by grind⟩

-- At the two optimal odd sizes the strict majority rule fixes n+1
-- entries. The two size edits and those entries leave the optimal core.
theorem retained_order :
    4279*(10000-8) > 4272*(10000-6) ∧
    4279*(1000-8) < 4272*(1000-6) := by decide

end Unification.Signalling.EchoWiring
