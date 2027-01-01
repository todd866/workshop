import KitLoad
import Mathlib.Tactic.Ring

/-! A contact between live circuits. The square obstruction, finite
    response counts and selection comparisons are formalised here.
    The reduction from asynchronous runs is in KIT_DOCK.md. -/
namespace KitDock

abbrev T := Fin 3
def all3 (f : T → ℕ) := f 0 + f 1 + f 2

-- Positions in an exchange at edge 0. At a funded cut p+x mod 3 is
-- the next right-led phase. The left job costs one of three units.
theorem tag_step : ∀ p x : T,
    (p.val+1 + KitLoad.next 3 1 x.val) % 3 = (p.val+x.val)%3 := by decide

-- a,b are the numbers of layers until the right arm must lead in
-- the two triangles. x,y are the first funded rung charges.
def opposed (a b : T) (x : Fin 2) (y : Fin 5) (n : ℕ) : Bool :=
  let left0 := decide (1 ≤ KitLoad.state 2 1 x.val n)
  let left1 := decide (2 ≤ KitLoad.state 5 2 y.val n)
  ((n%3 == a.val) && left0 && !left1) ||
  ((n%3 == b.val) && !left0 && left1)

set_option maxHeartbeats 1600000 in
theorem obstruction : ∀ (a b : T) (x : Fin 2) (y : Fin 5), a ≠ b →
    ∃ n : Fin 11, opposed a b x y n.val = true := by decide

-- A directed cycle of same-layer precedences. Each required predecessor
-- must have completed before the corresponding site may advance.
theorem barrier (j : ℕ) (f : ℕ → Fin 4 → ℕ) (init : ∀ i, f 0 i ≤ j)
    (step : ∀ n i, f (n+1) i ≤ f n i + 1)
    (waits : ∀ n i, f n i = j → j < f (n+1) i → j < f n (i+1)) :
    ∀ n i, f n i ≤ j := by
  intro n
  induction n with
  | zero => exact init
  | succ n ih =>
    intro i
    by_contra! h
    have := step n i
    have hi := ih i
    exact (Nat.not_lt_of_ge (ih (i+1))) (waits n i (by omega) h)

-- Source ports both at phase zero by rotation. In a target layer p
-- with right-led edge j, sites j+1,j+2,j move in that order.
def atCut (p j cut i : T) : T :=
  if (i+2-j).val < cut.val then p+1 else p

def compatibleCuts (x : T) (rev : Bool) : ℕ :=
  all3 fun p => all3 fun cut =>
    let j := if rev then x-p else p-x
    let u := atCut p j cut 0
    let v := atCut p j cut 1
    if (u == 1 && v == 2) || (u == 2 && v == 1) then 0 else 1

def winsAt (x : T) : ℕ := if x = 1 then 7 else 8
theorem cuts : ∀ (x : T) (h : Bool), compatibleCuts x h = winsAt x := by decide

-- The 18 source cuts after a low. For each p and x there are two
-- completions. The third site can still be one behind in just one
-- completion when x is not 2. Index those completions by h.
def remote (p x : T) (h : Bool) : T := if h && x != 2 then p-1 else p
def pay (p x a : T) : ℕ := if p+x = a then winsAt x else 0
def countP (p a : T) := all3 fun x => 2 * pay p x a
def countX (x a : T) := all3 fun p => 2 * pay p x a
def countZX (z x a : T) :=
  pay z x a + (if x = 2 then pay z x a else pay (z+1) x a)
def countZ (z a : T) := all3 fun x => countZX z x a

theorem inverse_observation : ∀ (p x z : T) (h : Bool),
    remote p x h = z ↔ p = if h && x != 2 then z+1 else z := by decide

theorem blind : ∀ a : T, (all3 fun p => countP p a) = 46 := by decide
theorem phase : ∀ p a : T, countP p a ≤ 16 ∧ countP p p = 16 := by decide
theorem stock : ∀ x a : T, countX x a = 2 * winsAt x := by decide
theorem third : ∀ z a : T, countZ z a ≤ 23 ∧ countZ z (z-1) = 23 := by decide
theorem third_stock : ∀ z x a : T,
    countZX z x a ≤ countZX z x (z+x) ∧
    (all3 fun y => countZX z y (z+y)) = 31 := by decide
theorem joint : ∀ p x a : T,
    pay p x a ≤ pay p x (p+x) ∧ (all3 fun y => 2 * pay p y (p+y)) = 46 := by decide

-- Accumulate even partial work. Each live case earns 2R. A failure
-- earns at most 24 payments. There are 162 equally weighted cases.
def lo (r n : ℕ) := n * (2*r)
def hi (r n : ℕ) := lo r n + (162-n)*24

theorem long_run (r : ℕ) (h : 207 ≤ r) :
    5 * hi r 48 < 6 * lo r 46 ∧
    6 * hi r 46 < 5 * lo r 69 ∧
    5 * hi r 69 < 4 * lo r 93 ∧
    4 * hi r 93 < 4 * lo r 138 ∧
    3 * (162 * (2*r)) < 4 * lo r 138 := by
  unfold hi lo
  omega

-- At 64 the exact recurrence in kit_dock.py supplies narrower
-- envelopes than the uniform 24 bound. All quantities retain the
-- common factor of 162 so there is no rounding.
structure Bounds where
  base : ℕ
  localOne : ℕ
  side : ℕ
  bothSide : ℕ
  pair : ℕ
  h0 : 6540 ≤ base ∧ base ≤ 6816
  h1 : 7056 ≤ localOne ∧ localOne ≤ 7416
  hz : 9237 ≤ side ∧ side ≤ 9417
  hs : 12315 ≤ bothSide ∧ bothSide ≤ 12441
  hp : pair = 17664

theorem trap (b : Bounds) :
    5*b.localOne < 6*b.base ∧ 6*b.base < 4*b.pair := by
  have := b.h0
  have := b.h1
  have := b.hp
  omega

theorem route (b : Bounds) :
    6*b.base < 5*b.side ∧ 5*b.side < 4*b.bothSide ∧ 4*b.bothSide < 4*b.pair := by
  have := b.h0
  have := b.hz
  have := b.hs
  have := b.hp
  omega

-- Standalone proportional-share calculation for this example.
namespace Contest
def tasks (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => tasks g k + g k

def output (budget : ℕ) (g : ℕ → ℕ) (k : ℕ) := (budget-k) * tasks g k

def wins (budget : ℕ) (g : ℕ → ℕ) (k : ℕ) :=
  output budget g k < output budget g (k+1)

theorem share_gain (x y u v : ℕ) (hx : 0 < x) (hy : 0 < y) :
    x * (x * u + y * v) < (x * u) * (x+y) ↔ v < u := by
  rw [show x * (x * u + y * v) = x*x*u + x*y*v by ring,
      show x * u * (x+y) = x*x*u + x*y*u by ring, Nat.add_lt_add_iff_left]
  exact Nat.mul_lt_mul_left (Nat.mul_pos hx hy)

end Contest

-- The contest starts with no output at order zero. Count one base
-- interface and give it one compensating budget unit. Then there
-- are still 6, 5 and 4 productive attempts at 0, 1 and 2 readings.
def gains (b : Bounds) : ℕ → ℕ
  | 0 => b.base
  | 1 => b.localOne - b.base
  | 2 => b.pair - b.localOne
  | _ => 0

theorem bridge (b : Bounds) :
    Contest.output 7 (gains b) 1 = 6*b.base ∧
    Contest.output 7 (gains b) 2 = 5*b.localOne ∧
    Contest.output 7 (gains b) 3 = 4*b.pair := by
  have := b.h0
  have := b.h1
  have := b.hp
  simp [Contest.output, Contest.tasks, gains]
  omega

theorem selection (b : Bounds) (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    ¬ Contest.wins 7 (gains b) 1 ∧
    x * (x * Contest.output 7 (gains b) 3 + y * Contest.output 7 (gains b) 1)
      < (x * Contest.output 7 (gains b) 3) * (x+y) := by
  rw [Contest.share_gain _ _ _ _ hx hy]
  unfold Contest.wins
  rw [(bridge b).1, (bridge b).2.1, (bridge b).2.2]
  exact ⟨Nat.not_lt_of_ge (trap b).1.le, (trap b).2⟩

end KitDock
