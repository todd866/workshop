import Mathlib

/-! A local choice to wait on the first post, followed by a separate indexed draw.
The observer knows which port was first. A tie coin is independent of both rotors.
The two links have five visits in half the deployments and six in the rest.
Nine reserve tickets and the module price are model inputs. -/
namespace KitDefer

abbrev Gate := Bool × Bool
def off : Gate := (false, false)
def copy : Gate := (false, true)
def run (g : Gate) (b : Bool) : Bool := if b then g.2 else g.1

def active (g : Gate) : Bool := run g false != run g true

def cost (g : Gate) : ℤ := if active g then 2 else 0

-- false denotes the first port A, true denotes B, none is a stall.
def race (wa wb coin : Bool) : Option Bool :=
  if wa && wb then none else if wa == wb then some coin else some wa

theorem stall (u v c : Bool) : race u v c = none ↔ u = true ∧ v = true := by
  decide +revert

theorem coexist (a b : Gate) :
    (∀ x y : Bool, race (run a x) (run b y) false ≠ none) ↔
    a = off ∨ b = off := by decide +revert

def hits (a b c d : Gate) (x y coin : Bool) : ℤ :=
  match race (run a x) (run b y) coin with
  | none => 0
  | some first => (if run c first == x then 1 else 0) +
                  (if run d first == y then 1 else 0)

def count (a b c d : Gate) : ℤ :=
  let f := hits a b c d
  f false false false + f false false true + f false true false + f false true true +
  f true false false + f true false true + f true true false + f true true true

-- 64 tickets per correct guess × 1/2 usable banks × 1/8 per input triple.
def weight (a b c d : Gate) : ℤ :=
  9 + 4 * count a b c d - cost a - cost b - cost c - cost d

def matched (a b c d : Gate) : Prop :=
  (active a = true ∧ b = off ∧ c = a ∧ active d = false) ∨
  (active b = true ∧ a = off ∧ (∀ t, run d t = run b (!t)) ∧ active c = false)

instance (a b c d : Gate) : Decidable (matched a b c d) := by
  unfold matched
  infer_instance

set_option maxHeartbeats 1400000 in
theorem best (a b c d : Gate) :
    weight a b c d ≤ 45 ∧ (weight a b c d = 45 ↔ matched a b c d) := by
  decide +revert

theorem solo (a c : Gate) (h : a = off ∨ c = off) :
    weight a off c off ≤ 41 := by
  revert h
  decide +revert

theorem step_cost :
    weight off off off off = 41 ∧ weight copy off off off = 39 ∧
    weight off off copy off = 39 ∧ weight copy off copy off = 45 := by decide

-- A uniform independent phase makes any prediction correct half the time.
def served (a b : Gate) (x y : Bool) : ℤ :=
  if race (run a x) (run b y) false == none then 0 else 1

def scrambled (a b c d : Gate) : ℤ :=
  let f := served a b
  9 + 8 * (f false false + f false true + f true false + f true true)
    - cost a - cost b - cost c - cost d

theorem scrambled_best (a b c d : Gate) :
    scrambled a b c d ≤ 41 ∧ (matched a b c d → scrambled a b c d = 37) := by
  decide +revert

def mix (r group own : ℚ) : ℚ := r * group + (1-r)*own

-- At an existing matched decoder, changing an eager port into an
-- informative port trades two private tickets for eight group receipts.
theorem sender_threshold (r : ℚ) :
    mix r 39 9 < mix r 45 7 ↔ 1/4 < r := by
  unfold mix
  constructor <;> intro h <;> linarith

theorem reader_advantage (r : ℚ) : mix r 45 31 - mix r 39 25 = 6 := by
  unfold mix
  ring

theorem costly_first_step (r : ℚ) :
    mix r 39 7 - mix r 41 9 = -2 ∧ mix r 39 23 - mix r 41 25 = -2 := by
  unfold mix
  constructor <;> ring

-- Componentwise floors give a certified lower bound. The complement
-- of the other entries gives the upper bound without error cancellation.
theorem mass_interval (u v a b : ℚ) (mass : u + v = 1) (lo : a ≤ u) (rest : b ≤ v) :
    a ≤ u ∧ u ≤ a + (1 - (a + b)) := by constructor <;> linarith

end KitDefer
