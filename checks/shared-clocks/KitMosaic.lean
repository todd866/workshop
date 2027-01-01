import Mathlib

/-! Finite enumeration and inequalities for KIT_MOSAIC.md.
The spatial probability estimates are written arguments. -/
namespace KitMosaic

/-- A row is a bit mask, site zero in the lowest bit. Seam j joins
sites j and j+1. The public note numbers seams starting at one. -/
def unequal (s j : ℕ) : Bool := s.testBit j != s.testBit (j+1)

def paint (s j : ℕ) (b : Bool) : ℕ :=
  if b then s ||| (3 <<< j) else s &&& (31 - (3 <<< j))

/-- Scan one cycle and resume just after the first mismatch. -/
def scan (s : ℕ) (order : List ℕ) : Option (ℕ × List ℕ) :=
  match order.dropWhile (fun j => !(unequal s j)) with
  | [] => none
  | j :: rest => some (j, rest ++ order.take (order.length - rest.length))

/-- At most four mismatches can be affordable. Each bit of the tape
selects the new common endpoint value at the next mismatch. -/
def play : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, s, _, _, _ => s == 0 || s == 31
  | k+1, s, used, tape, order =>
    match scan s order with
    | none => s == 0 || s == 31
    | some (j, next) =>
      if used.testBit j then false
      else play k (paint s j (tape.testBit 0)) (used ||| (1 <<< j)) (tape >>> 1) next

def count (order : List ℕ) : ℕ :=
  ((List.range 512).filter fun v => play 4 (v % 32) 0 (v / 32) order).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem forward : count [0,1,3,2] = 250 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem reverse_order : count [2,3,1,0] = 262 := by decide +kernel

/-- The four knobs choose first/second appearances in 34234121,
ordered by the selected times. Each list is in mask order, with
seam one in the least significant bit. Indices below start at zero. -/
def evenOrders : List (List ℕ) :=
  [[2,3,1,0],[2,3,1,0],[3,1,2,0],[3,2,0,1],
   [2,1,3,0],[2,3,0,1],[1,2,3,0],[2,3,1,0]]
def oddOrders : List (List ℕ) :=
  [[2,3,1,0],[2,3,0,1],[3,1,2,0],[3,2,1,0],
   [2,1,3,0],[2,3,1,0],[1,2,3,0],[2,3,0,1]]

def orderFor (v : ℕ) : List ℕ :=
  ([2,3,1,2,3,0,1,0] : List ℕ).zipIdx |>.filterMap fun (j,i) =>
    if v.testBit j == (([2,3,1,2,3,0,1,0] : List ℕ).take i).contains j
    then some j else none

def orders (b : Bool) : List (List ℕ) :=
  ((List.range 16).filter fun v =>
    (((v.testBit 0 ^^ v.testBit 1) ^^ v.testBit 2) ^^ v.testBit 3) == b).map orderFor

theorem knobs : orders false = evenOrders ∧ orders true = oddOrders := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem high_order :
    ((orders false).map count).sum = 2080 ∧ ((orders true).map count).sum = 2084 := by
  rw [knobs.1,knobs.2]
  decide +kernel

theorem parity_selection (g : ℚ) (hg : 0 < g) :
    5*g*((((orders false).map count).sum:ℚ)/4096-3/32) < 6*(1415*g/4096) ∧
    6*(1415*g/4096) < 5*g*((((orders true).map count).sum:ℚ)/4096-3/32) := by
  rw [high_order.1, high_order.2]
  constructor <;> linarith

/-- Five adjustable cells on one line, one adjustable and four rigid
on the other. The baseline cancels when comparing per capita output. -/
theorem contest (b g c p r : ℚ) :
    6*(b+g*r) < 5*(b-c+g*p)+(b-c+g*r) ↔ 6*c < 5*g*(p-r) := by
  constructor <;> intro h <;> linarith

theorem sign_change (g : ℚ) (hg : 0 < g) :
    5*g*((count [0,1,3,2]:ℚ)/512-3/32) < 6*(65*g/192) ∧
    6*(65*g/192) < 5*g*((count [2,3,1,0]:ℚ)/512-3/32) := by
  rw [forward,reverse_order]
  constructor <;> linarith

/-- Number of unordered pairs of different colours in a window. -/
def pairs (m x : ℚ) := x*(m-x)

theorem inside (m x : ℚ) :
    (pairs m (x-1) + pairs m (x+1))/2 = pairs m x - 1 := by
  unfold pairs; ring

theorem boundary {m x r : ℚ} (size : m ≤ 2*r) (lo : 0 ≤ x) (hi : x ≤ m) :
    (pairs m (x+1) - pairs m x)/2 ≤ r - 1/2 ∧
    (pairs m (x-1) - pairs m x)/2 ≤ r - 1/2 := by
  unfold pairs
  constructor <;> linarith

theorem area {m x r : ℚ} (size : m ≤ 2*r) (hm : 0 ≤ m) :
    pairs m x ≤ r^2 := by
  unfold pairs
  nlinarith [sq_nonneg (2*x-m)]

/-- W n d sums the first n radii with weights 1/r - 1/(r+1).
The last full-line term d(n)/n is handled separately. -/
def W (n : ℕ) (d : ℕ → ℚ) : ℚ :=
  ∑ j ∈ Finset.range n, d (j+1) * (1/((j:ℚ)+1) - 1/((j:ℚ)+2))

theorem tail (d : ℕ → ℚ) {h n : ℕ} (hn : h ≤ n)
    (one : ∀ r, h < r → r ≤ n → d r = 1) :
    W n d + 1/((n:ℚ)+1) = W h d + 1/((h:ℚ)+1) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have k := ih (fun r hr hu => one r hr (by omega))
    unfold W at *
    rw [Finset.sum_range_succ, one (n+1) (by omega) le_rfl]
    push_cast
    rw [show (n:ℚ)+1+1 = (n:ℚ)+2 by ring]
    linarith

theorem central (d : ℕ → ℚ) (n : ℕ)
    (one : ∀ r, 0 < r → r ≤ n → d r = 1) :
    W n d + 1/((n:ℚ)+1) = 1 := by
  simpa [W] using tail d (Nat.zero_le n) one

/-- d is the conditional drop of each window. The boundary may gain
pairs, but the larger windows compensate. Here h = j+1. -/
theorem off_centre (d : ℕ → ℚ) (j n : ℕ) (hn : j+1 ≤ n)
    (zero : ∀ r, 0 < r → r ≤ j → d r = 0)
    (edge : 1/2 - ((j:ℚ)+1) ≤ d (j+1))
    (one : ∀ r, j+1 < r → r ≤ n → d r = 1) :
    1/(2*((j:ℚ)+1)*((j:ℚ)+2)) ≤ W n d + 1/((n:ℚ)+1) := by
  rw [tail d hn one]
  have z : W j d = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [zero (i+1) (by omega) (Finset.mem_range.mp hi), zero_mul]
  have k : W (j+1) d = W j d + d (j+1)*(1/((j:ℚ)+1)-1/((j:ℚ)+2)) :=
    Finset.sum_range_succ _ _
  rw [k,z]
  push_cast
  have a : 0 < (j:ℚ)+1 := by positivity
  have b : 0 < (j:ℚ)+2 := by positivity
  rw [show (j:ℚ)+1+1 = (j:ℚ)+2 by ring]
  field_simp
  linarith

theorem balance (x : ℚ) : ((x-2)^2 + (x+2)^2)/2 = x^2+4 := by ring

/-- Conditional fourth-moment budget. v is remaining variance capacity. -/
def reserve (x v : ℚ) := x^4 + 6*x^2*v + 3*v^2

theorem fair_step (x v a : ℚ) :
    (reserve (x+a) (v-a^2) + reserve (x-a) (v-a^2))/2 =
    reserve x v - 2*a^4 := by
  unfold reserve; ring

theorem terminal {x v : ℚ} (hv : 0 ≤ v) : x^4 ≤ reserve x v := by
  unfold reserve
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

/-- A finite tree of conditionally symmetric increments. At a branch,
the two child subtrees can use completely different future rules. -/
inductive Noise where
  | done
  | step (a : ℚ) (left right : Noise)

def Noise.fits : Noise → ℚ → Prop
  | .done, v => 0 ≤ v
  | .step a l r, v => l.fits (v-a^2) ∧ r.fits (v-a^2)

def Noise.fourth : Noise → ℚ → ℚ
  | .done, x => x^4
  | .step a l r, x => (l.fourth (x+a) + r.fourth (x-a))/2

theorem tree_bound (t : Noise) (x v : ℚ) (h : t.fits v) :
    t.fourth x ≤ reserve x v := by
  induction t generalizing x v with
  | done => exact terminal h
  | step a l r hl hr =>
    obtain ⟨h₁,h₂⟩ := h
    rw [Noise.fourth]
    linarith only [hl (x+a) (v-a^2) h₁, hr (x-a) (v-a^2) h₂,
      fair_step x v a, show 0 ≤ a^4 by positivity]

theorem fourth_bound (t : Noise) (v : ℚ) (h : t.fits v) :
    t.fourth 0 ≤ 3*v^2 := by
  simpa [reserve] using tree_bound t 0 v h

theorem finite_flip :
    (1-63*(1/2:ℚ)^8) - 1/2^31 > 1/2 ∧
    (64+4*63*6:ℚ)/64^2 < 1/2 := by norm_num

end KitMosaic
