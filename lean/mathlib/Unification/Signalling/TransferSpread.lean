import Unification.Signalling.TransferChoice

/-! Inherited response under a single timing opportunity per cohort. -/
namespace Unification.Signalling.TransferSpread
open Lean.Grind Std TransferChoice

-- q is one family's probability of getting the opportunity, k is carrier count.
def carrier (base q k own w : Rat) := base+q*(own+(k-1)*w)
def resident (base q k w : Rat) := base+q*k*w

theorem gap (base q k own w : Rat) :
    carrier base q k own w - resident base q k w = q*(own-w) := by
  unfold carrier resident
  grind

theorem favoured (base q k v p c w : Rat) (hq : 0 < q) :
    resident base q k w < carrier base q k (net v p c true false) w ↔
      w+p*c < v := by
  have h := relative v p c w q hq
  unfold carrier resident
  grind

-- Multiplying by the common positive denominator gives the bias in one replacement.
theorem bias (k n a b : Rat) :
    k*a*(n-k)-(n-k)*b*k = k*(n-k)*(a-b) := by grind

-- Sum of prefix products of resident/carrier ratios, including the empty product.
def normalizer : List Rat → Rat
  | [] => 1
  | r :: rs => 1+r*normalizer rs

-- First-step balance, written in successive differences after cancelling self-loops.
def balanced : List Rat → (Nat → Rat) → Prop
  | [], _ => True
  | r :: rs, f => f 2 - f 1 = r*(f 1-f 0) ∧ balanced rs (fun i => f (i+1))

theorem telescope (rs : List Rat) (f : Nat → Rat) (h : balanced rs f) :
    f (rs.length+1)-f 0 = normalizer rs*(f 1-f 0) := by
  induction rs generalizing f with
  | nil => simp [normalizer]
  | cons r rs ih =>
    rw [balanced] at h
    have a := ih (fun i => f (i+1)) h.2
    have b := congrArg (fun z => normalizer rs*z) h.1
    rw [normalizer, List.length_cons]
    grind

theorem fixation (rs : List Rat) (f : Nat → Rat) (h : balanced rs f)
    (zero : f 0 = 0) (full : f (rs.length+1) = 1) :
    normalizer rs * f 1 = 1 := by
  have := telescope rs f h
  grind

theorem positive (rs : List Rat) (h : ∀ r ∈ rs, 0 < r) :
    0 < normalizer rs := by
  induction rs with
  | nil => simp [normalizer]; grind
  | cons r rs ih =>
    simp at h
    have := Rat.mul_pos h.1 (ih h.2)
    rw [normalizer]
    grind

theorem advantage (rs : List Rat) (h : ∀ r ∈ rs, 0 < r ∧ r < 1) :
    normalizer rs ≤ (rs.length : Rat)+1 ∧
    (rs ≠ [] → normalizer rs < (rs.length : Rat)+1) := by
  induction rs with
  | nil => simp [normalizer]; grind
  | cons r rs ih =>
    simp at h
    have bound := (ih h.2).1
    have pos := positive rs (by intro a ha; exact (h.2 a ha).1)
    have := Rat.mul_pos (show 0 < 1-r by grind) pos
    rw [normalizer, List.length_cons]
    grind

theorem disadvantage (rs : List Rat) (h : ∀ r ∈ rs, 1 < r) :
    (rs.length : Rat)+1 ≤ normalizer rs ∧
    (rs ≠ [] → (rs.length : Rat)+1 < normalizer rs) := by
  induction rs with
  | nil => simp [normalizer]; grind
  | cons r rs ih =>
    simp at h
    have bound := (ih h.2).1
    have := Rat.mul_pos (show 0 < r-1 by grind) (show 0 < normalizer rs by grind)
    rw [normalizer, List.length_cons]
    grind

end Unification.Signalling.TransferSpread
