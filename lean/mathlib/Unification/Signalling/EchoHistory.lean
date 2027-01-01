import Unification.Signalling.EchoContinuity

/-! Choosing a reversing site from an arbitrary history of anonymous flags. -/
namespace Unification.Signalling.EchoHistory
open EchoRelative

-- Every filter step with a symmetric kernel and a symmetric
-- observation preserves exchangeability of the two coordinates.
def swap (p : Bool × Bool) := (p.2,p.1)

def update (w : Bool × Bool → Nat) (k : Bool × Bool → Bool × Bool → Nat)
    (observe : Bool × Bool → Nat) (j : Bool × Bool) :=
  observe j * (w (false,false)*k (false,false) j + w (false,true)*k (false,true) j +
    w (true,false)*k (true,false) j + w (true,true)*k (true,true) j)

theorem preserve (w : Bool × Bool → Nat) (k : Bool × Bool → Bool × Bool → Nat)
    (observe : Bool × Bool → Nat) (j : Bool × Bool)
    (hw : ∀ i, w (swap i) = w i)
    (hk : ∀ i l, k (swap i) (swap l) = k i l)
    (ho : ∀ i, observe (swap i) = observe i) :
    update w k observe (swap j) = update w k observe j := by
  have move (i) : k i (swap j) = k (swap i) j := hk (swap i) j
  have cross : w (true,false) = w (false,true) := hw (false,true)
  unfold update
  rw [ho, move, move, move, move]
  simp only [swap, cross]
  grind

-- Weights a ≥ b for staying and crossing after relabelling if necessary.
-- Last flag off: old positions 01 and 10 have equal weight x, 11 has y.
theorem unflagged (a b x y : Nat) (h : b ≤ a) :
    let near := 2*x*a*b + y*b*b
    let side := x*(a*a+b*b) + y*a*b
    let far := 2*x*a*b + y*a*a
    near ≤ side ∧ near ≤ far := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  dsimp
  constructor <;> grind

-- Last flag on: the old position is 00.
theorem flagged (a b : Nat) (h : b ≤ a) :
    b*b ≤ b*a ∧ b*b ≤ a*a :=
  ⟨Nat.mul_le_mul_left b h, Nat.mul_le_mul h h⟩

-- Conditional weight of the current flag for each starting distance.
def signal (flag : Bool) (d : Fin 3) :=
  if flag then errors d d else 8192 - errors d d

theorem dispersed : ∀ (flag : Bool) (d : Fin 3),
    2*signal flag d ≤ signal flag 0 + 2*signal flag 1 + signal flag 2 := by
  decide

-- For either value of today's flag, m copies of every starting
-- position cost at least m times the chosen site's likelihood.
-- The trace is fair, so fix its value and compare the two actions.
theorem floor (flag reverse : Bool) (d : Fin 3) (m site other : Nat)
    (hs : m*signal flag d ≤ site)
    (ho : m*(signal flag 0 + 2*signal flag 1 + signal flag 2 - signal flag d) ≤ other) :
    m*signal flag d ≤ if reverse then other else site := by
  cases reverse
  · exact hs
  · have h := dispersed flag d
    exact Nat.le_trans (Nat.mul_le_mul_left m (by omega)) ho

theorem both_flags : ∀ d : Fin 3, signal true d + signal false d = 8192 := by
  decide

-- Sum the selected minimum over the four equiprobable old positions.
theorem average (a b : Nat) : b*b + (2*a*b + b*b) = 2*b*(a+b) := by
  grind

theorem comparison (a b : Nat) :
    1663*(a+b) < 4096*b ↔ 1663*a < 2433*b := by omega

end Unification.Signalling.EchoHistory
