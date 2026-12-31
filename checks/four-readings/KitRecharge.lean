import KitRelay

/-! The two-route load, its reserve and the four-reading example.
See README.md for the assumptions and the probabilistic argument. -/
namespace KitRecharge

open KitRelay

abbrev Rule := Bool × Bool

def polarity (r : Rule) (x : Bool) := if x then r.2 else r.1

def site (p r : Bool) (g : Rule) : Site := ⟨p, r, polarity g r⟩

def slip (s t : Site) := jump s t false + jump t s false

theorem offsets (s t : Site) :
    -1 ≤ jump s t false ∧ jump s t false ≤ 1 ∧
    (slip s t = 0 ∨
      (jump s t false = 1 ∧ jump t s false = 1) ∨
      (jump s t false = -1 ∧ jump t s false = -1)) := by
  cases s
  cases t
  decide +revert

theorem same_source (s t : Site) (m : ℤ) :
    (m - jump s t false = m + jump t s false) ↔
    (s.c = t.c ∨ s.p = t.p) := by
  rw [show s.c = t.c ∨ s.p = t.p ↔ agrees s t false by simp [agrees],
    ← join_test]
  omega

-- If the sink can make post m+2, the receiver and the other sender
-- have already posted the indices used by the load at m.
theorem ready (m i j r a b : ℤ) (progress : j = m+1)
    (legal : b+j-r ≤ 0) (pending : -1 ≤ a+i-r) :
    m + b ≤ r ∧ m + b - a ≤ i := by omega

-- On a slipped pair, each sender is at most one post ahead of
-- the other, using one of the two common receivers.
theorem neighbour_cap (x y r a b : ℤ) (diff : a-b = 1)
    (left : a+x-r ≤ 1) (right : -1 ≤ b+y-r) : x ≤ y+1 := by omega

def badStarts (g h : Rule) : ℤ :=
  twice fun p => twice fun r => twice fun u => twice fun v =>
    bit (decide (slip (site p r g) (site u v h) ≠ 0))

theorem bad_table (g h : Rule) :
    badStarts g h =
      if g.1 != g.2 || h.1 != h.2 then 4 else if g == h then 0 else 8 := by
  decide +revert

def pulse (x : Bool) : ℤ := if x then -1 else 1

def load (x y : Bool) : ℤ := (pulse x + pulse y)^2 / 2
def waste (x y : Bool) : ℤ := (pulse x - pulse y)^2 / 2

theorem passive (x y : Bool) :
    load x y + waste x y = 2 ∧ load x y = (if x = y then 2 else 0) := by
  decide +revert

-- The invertible two-step difference filter keeps the two seeds.
def compareWord (a b : Bool) : List Bool → List Bool
  | [] => []
  | x :: xs => (a ^^ x) :: compareWord b x xs

def rebuild (a b : Bool) : List Bool → List Bool
  | [] => []
  | z :: zs => (a ^^ z) :: rebuild b (a ^^ z) zs

theorem invert (a b : Bool) (xs : List Bool) :
    rebuild a b (compareWord a b xs) = xs ∧
    compareWord a b (rebuild a b xs) = xs := by
  induction xs generalizing a b with
  | nil => simp [rebuild, compareWord]
  | cons x xs ih =>
    cases a <;> cases x <;>
      simp [compareWord, rebuild, (ih b true).1, (ih b false).1,
        (ih b true).2, (ih b false).2]

-- One energy unit is spent before any return. A full reserve pays
-- out one token on success. The empty reserve cannot start a draw.
def pay (r : ℕ) (good : Bool) : ℕ × ℕ :=
  if r = 0 then (0,0) else if good then (min 2 (r+1), if r = 2 then 1 else 0)
  else (r-1,0)

theorem stock_balance (r : ℕ) (good : Bool) (hr : 0 < r) (cap : r ≤ 2) :
    (pay r good).1 + (pay r good).2 + 1 = r + (if good then 2 else 0) ∧
    (pay r good).1 ≤ 2 := by
  interval_cases r <;> cases good <;> decide

def run (r : ℕ) : List Bool → ℕ × ℕ
  | [] => (r, 0)
  | x :: xs =>
    let p := pay r x
    let rest := run p.1 xs
    (rest.1, p.2 + rest.2)

theorem recurrent (n : ℕ) : run 2 (List.replicate n true) = (2,n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, run]
    simp [show pay 2 true = (2,1) from rfl, ih, Nat.add_comm]

theorem stalls (xs : List Bool) : run 2 (false :: false :: xs) = (0,0) := by
  have hz : run 0 xs = (0,0) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [run, show pay 0 x = (0,0) from rfl, ih]
  simpa [run, show pay 2 false = (1,0) from rfl,
    show pay 1 false = (0,0) from rfl] using hz

-- Binary words written with the first symbol in the least significant bit.
def clumped : ℕ := 2797052
def spaced : ℕ := 184352942
def symbolAt (w i : ℕ) : Bool := (w / 2^(i%28)) % 2 == 1

def misses (w lag : ℕ) := ((List.range 28).filter
  fun i => symbolAt w i != symbolAt w (i+lag)).length

def faults (w : ℕ) := ((List.range 28).filter fun i =>
  (symbolAt w i != symbolAt w (i+2)) && (symbolAt w (i+1) != symbolAt w (i+3))).length

theorem balanced :
    ((List.range 28).filter (symbolAt clumped)).length = 14 ∧
    ((List.range 28).filter (symbolAt spaced)).length = 14 := by decide

set_option maxHeartbeats 700000 in
theorem lag_table (i : Fin 28) :
    misses clumped i.val = misses spaced i.val ∧
      (i.val = 0 ∨ 0 < misses clumped i.val) := by decide +revert

theorem paired_faults :
    misses clumped 2 = 6 ∧ misses spaced 2 = 6 ∧
    faults clumped = 2 ∧ faults spaced = 0 := by decide

def feed (w i : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => (symbolAt w i == symbolAt w (i+2)) :: feed w (i+1) n

-- Direct consistency with the same reserve machine for arbitrary prefixes.
def scan (w i r s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (r,s)
  | n+1 =>
    let a := pay r (symbolAt w i == symbolAt w (i+2))
    scan w (i+1) a.1 (s+a.2) n

theorem scan_eq (w i r s n : ℕ) :
    scan w i r s n = ((run r (feed w i n)).1, s + (run r (feed w i n)).2) := by
  induction n generalizing i r s with
  | zero => simp [scan, run, feed]
  | succ n ih =>
    rw [scan, feed, run]
    simp only [ih, Nat.add_assoc]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem clumped_stops (i : Fin 28) :
    (scan clumped i.val 2 0 20).1 = 0 ∧ (scan clumped i.val 2 0 20).2 ≤ 15 := by
  decide +revert

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem spaced_paid (i : Fin 28) :
    0 < (scan spaced i.val 2 0 108).1 ∧ (scan spaced i.val 2 0 108).2 / 20 = 3 ∧
      60 ≤ (scan spaced i.val 2 0 108).2 ∧ (scan spaced i.val 2 0 108).2 ≤ 64 := by
  decide +revert

def win (pairs : ℕ) : ℚ := 3/4*(7/16) + 1/4 * (7/(7+((pairs-1:ℕ):ℚ)))

theorem reversal : win 0 = 37/64 ∧ win 6 = 91/192 ∧ win 6 < 1/2 ∧ 1/2 < win 0 := by
  norm_num [win]

-- Count how many of the two common sign orientations match a target
-- triple. Averaging over starting positions only requires pair products.
def hit3 (a b c u v w : Bool) : ℤ :=
  bit ((a == u) && (b == v) && (c == w)) +
  bit ((!a == u) && (!b == v) && (!c == w))

theorem three_readings (a b c u v w : Bool) :
    4 * hit3 a b c u v w = 1 +
      pulse a * pulse b * pulse u * pulse v +
      pulse b * pulse c * pulse v * pulse w +
      pulse a * pulse c * pulse u * pulse w := by decide +revert

def sumFour (w : ℕ) : ℤ :=
  ((List.range 28).map (fun i => pulse (symbolAt w i) * pulse (symbolAt w (i+1)) *
    pulse (symbolAt w (i+2)) * pulse (symbolAt w (i+3)))).sum

theorem four_readings : sumFour clumped = 12 ∧ sumFour spaced = 4 := by decide

-- Value of the standard hitting formula, conditional on the walk
-- derivation. Use integer powers to keep this certificate small.
theorem ratio_certificate :
    let left := 10 * 37^63 * (101^64 - 91^64 : ℤ)
    let right := 10 * 91^63 * (37^64 - 27^64 : ℤ)
    1941 * right < left ∧ left < 1942 * right := by norm_num

end KitRecharge
