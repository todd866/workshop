import Unification.Signalling.EchoEncoding

/-! A local decoder connection and the effect of copying its unused input. -/
namespace Unification.Signalling.EchoLinks
open Lean.Grind Std

-- Each pair stores a response bit and an incoming connection.
def readFrom (p : Bool) : List (Bool × Bool) → List Bool
  | [] => []
  | (b,g) :: s => (b ^^ (g && p)) :: readFrom (b ^^ (g && p)) s

def recode (p : Bool) : List (Bool × Bool) → List (Bool × Bool)
  | [] => []
  | (a,g) :: s => (a ^^ (g && p),g) :: recode a s

theorem complete (p : Bool) (s : List (Bool × Bool)) :
    readFrom p (recode p s) = s.map Prod.fst ∧
    (recode p s).map Prod.snd = s.map Prod.snd := by
  induction s generalizing p with
  | nil => exact ⟨rfl,rfl⟩
  | cons x s ih =>
    obtain ⟨a,g⟩ := x
    cases a <;> cases g <;> cases p <;> simp [recode, readFrom, ih]

theorem silent (b g p : Bool) :
    ((b ^^ (g && p)) = (b ^^ (g && (!p))) ↔ g = false) ∧
    ((b ^^ (g && p)) = (b ^^ ((!g) && p)) ↔ p = false) := by
  cases b <;> cases g <;> cases p <;> decide

variable {R : Type} [CommRing R]

theorem imbalance (a b c d rate stay q incoming common : R)
    (ha : rate*a = stay*a+incoming) (hb : rate*b = stay*b+common)
    (hc : rate*c = stay*c+common) (hu : rate*d = stay*q*d+incoming) :
    (rate-stay)*(a+b-(c+d)) = stay*(1-q)*d := by grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

-- The two single-on types share all incoming mutations.
-- The double-on type has relative return q. Stay is 1-2u.
theorem closed_majority (a b c d rate stay q incoming common : R)
    (hr : stay < rate) (hs : 0 < stay) (hq : q < 1) (hd : 0 < d)
    (ha : rate*a = stay*a+incoming) (hb : rate*b = stay*b+common)
    (hc : rate*c = stay*c+common) (hu : rate*d = stay*q*d+incoming) :
    a+b > c+d := by
  have gain := OrderedRing.mul_pos
    (OrderedRing.mul_pos hs (show 0 < 1-q by grind)) hd
  have id := imbalance a b c d rate stay q incoming common ha hb hc hu
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_nonneg (show 0 ≤ rate-stay by grind)
    (show 0 ≤ c+d-(a+b) by grind)
  grind

end Unification.Signalling.EchoLinks
