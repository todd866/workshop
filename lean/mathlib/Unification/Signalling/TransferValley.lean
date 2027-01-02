import Unification.Signalling.TransferSlots

namespace Unification.Signalling.TransferValley

open Unification.Signalling.TransferSlots

/-- Maximum number of probes along any branch of a plan. -/
def depth : Plan → Nat
  | .share => 0
  | .refuse => 0
  | .probe a b => max (depth a) (depth b) + 1

/-- Terminal action with no probes. -/
def IsLeaf : Plan → Prop
  | .share => True
  | .refuse => True
  | .probe _ _ => False

theorem depth_eq_zero_of_isLeaf {p : Plan} (h : IsLeaf p) : depth p = 0 := by
  cases p with
  | share => rfl
  | refuse => rfl
  | probe _ _ => cases h

theorem isLeaf_iff_depth_eq_zero (p : Plan) : IsLeaf p ↔ depth p = 0 := by
  cases p with
  | share => simp [IsLeaf, depth]
  | refuse => simp [IsLeaf, depth]
  | probe _ _ => simp [IsLeaf, depth]

/-- Single local plan edit: splitting a leaf into two leaves, reverse collapse,
flipping a leaf action, or recursively editing one subtree of a probe. -/
inductive Edit : Plan → Plan → Prop where
  | split {p a b : Plan} : IsLeaf p → IsLeaf a → IsLeaf b → Edit p (.probe a b)
  | collapse {a b p : Plan} : IsLeaf a → IsLeaf b → IsLeaf p → Edit (.probe a b) p
  | flipShare : Edit .share .refuse
  | flipRefuse : Edit .refuse .share
  | probeEmpty {a a' b : Plan} : Edit a a' → Edit (.probe a b) (.probe a' b)
  | probeFull {a b b' : Plan} : Edit b b' → Edit (.probe a b) (.probe a b')

theorem edit_symm {p q : Plan} (h : Edit p q) : Edit q p := by
  induction h with
  | split hp ha hb => exact .collapse ha hb hp
  | collapse ha hb hp => exact .split hp ha hb
  | flipShare => exact .flipRefuse
  | flipRefuse => exact .flipShare
  | probeEmpty _ ih => exact .probeEmpty ih
  | probeFull _ ih => exact .probeFull ih

/-- Every single local edit changes `depth` by at most `1`. -/
theorem edit_depth_step {p q : Plan} (h : Edit p q) :
    depth p ≤ depth q + 1 ∧ depth q ≤ depth p + 1 := by
  induction h with
  | split hp ha hb =>
    have h1 := depth_eq_zero_of_isLeaf hp
    have h2 := depth_eq_zero_of_isLeaf ha
    have h3 := depth_eq_zero_of_isLeaf hb
    simp only [depth, h1, h2, h3]
    exact ⟨by omega, by omega⟩
  | collapse ha hb hp =>
    have h1 := depth_eq_zero_of_isLeaf ha
    have h2 := depth_eq_zero_of_isLeaf hb
    have h3 := depth_eq_zero_of_isLeaf hp
    simp only [depth, h1, h2, h3]
    exact ⟨by omega, by omega⟩
  | flipShare =>
    simp only [depth]
    exact ⟨by omega, by omega⟩
  | flipRefuse =>
    simp only [depth]
    exact ⟨by omega, by omega⟩
  | probeEmpty _ ih =>
    rcases ih with ⟨h1, h2⟩
    simp only [depth]
    exact ⟨by omega, by omega⟩
  | probeFull _ ih =>
    rcases ih with ⟨h1, h2⟩
    simp only [depth]
    exact ⟨by omega, by omega⟩

/-- Finite edit path from `p` to `r` recording every visited plan. -/
inductive EditPath : Plan → Plan → List Plan → Prop where
  | single (p : Plan) : EditPath p p [p]
  | cons {p q r : Plan} {rest : List Plan} :
      Edit p q → EditPath q r rest → EditPath p r (p :: rest)

/-- Discrete intermediate value property for `depth` along any finite edit path. -/
theorem editPath_hits_depth {p r : Plan} {path : List Plan}
    (hpath : EditPath p r path) (k : Nat) :
    depth p ≤ k → k ≤ depth r → ∃ m ∈ path, depth m = k := by
  induction hpath with
  | single p =>
    intro hlo hhi
    exact ⟨p, by simp, by omega⟩
  | @cons p q r rest hstep _ ih =>
    intro hlo hhi
    by_cases hpk : depth p = k
    · exact ⟨p, by simp, hpk⟩
    · rcases edit_depth_step hstep with ⟨_, hqp⟩
      rcases ih (by omega) hhi with ⟨m, hm, hmk⟩
      exact ⟨m, by simp [hm], hmk⟩

/-- Net plan score `gross - expense`. -/
def score (gross expense : Plan → Int) (p : Plan) : Int :=
  gross p - expense p

theorem score_le_neg_cost_of_depth_two
    (gross expense : Plan → Int) (cost : Int)
    (hgross : ∀ q, depth q = 2 → gross q ≤ 0)
    (hexpense : ∀ q, depth q = 2 → cost ≤ expense q)
    {q : Plan} (hq : depth q = 2) :
    score gross expense q ≤ -cost := by
  have hg := hgross q hq
  have he := hexpense q hq
  unfold score
  omega

/-- Every finite edit path from depth `0` to depth `≥ 3` visits a depth-`2` plan
with `score ≤ -cost` whenever depth-`2` plans have `gross ≤ 0` and `expense ≥ cost`. -/
theorem depth_two_valley
    (gross expense : Plan → Int) (cost : Int)
    {p r : Plan} {path : List Plan}
    (hpath : EditPath p r path)
    (hp : depth p = 0) (hr : 3 ≤ depth r)
    (hgross : ∀ q, depth q = 2 → gross q ≤ 0)
    (hexpense : ∀ q, depth q = 2 → cost ≤ expense q) :
    ∃ m ∈ path, depth m = 2 ∧ score gross expense m ≤ -cost := by
  rcases editPath_hits_depth hpath 2 (by omega) (by omega) with ⟨m, hm, hm2⟩
  exact ⟨m, hm, hm2,
    score_le_neg_cost_of_depth_two gross expense cost hgross hexpense hm2⟩

end Unification.Signalling.TransferValley
