import Mathlib

namespace ClockSeam

-- The outgoing and incoming bits of a link contribute to the total phase.
def seam (linked a b : Bool) := xor a (if linked then a else b)

theorem paired (a b : Bool) : seam true a b = false := by cases a <;> rfl

theorem open_flip (a b : Bool) : seam false a (!b) = !(seam false a b) := by
  cases a <;> cases b <;> rfl

theorem reversible (x a b d : Bool) :
    xor (xor x (xor d (xor a b))) (xor d (xor a b)) = x := by
  decide +revert

-- Sweep a path of linked edges. The interior bits cancel.
def sweep (a : Bool) : List Bool → Bool
  | [] => false
  | b :: t => xor (xor a b) (sweep b t)

theorem endpoints (t : List Bool) (a : Bool) :
    sweep a t = xor a (t.foldl (fun _ y => y) a) := by
  induction t generalizing a with
  | nil => cases a <;> rfl
  | cons b t ih =>
    rw [sweep, ih, List.foldl_cons]
    cases a <;> cases b <;> cases t.foldl (fun _ y => y) true <;>
      cases t.foldl (fun _ y => y) false <;> simp

theorem closed (t : List Bool) (a : Bool) :
    sweep a (t ++ [a]) = false := by
  rw [endpoints, List.foldl_append]
  cases a <;> rfl

-- A balanced two-port mixer in units of half the input energy.
def power (x y : ℚ) := (x+y)^2
theorem conserve (x y : ℚ) : power x y + power x (-y) = 2*(x^2+y^2) := by
  unfold power
  ring

theorem blind (x y : ℚ) (h : x^2 + y^2 = 1) :
    (power x y + power x (-y))/2 = 1 := by rw [conserve,h]; norm_num

-- In a copied cohort with probability r, otherwise with independent partners.
def win (p r c : ℚ) (k : ℕ) := 1 + r + (1-r)*p^k - c

theorem invade (p r c : ℚ) (k : ℕ) :
    1 < win p r c k ↔ c < r + (1-r)*p^k := by
  unfold win
  constructor <;> intro h <;> linarith

theorem rare (p r c : ℚ) (k : ℕ) (hp : 0 ≤ p) (hr : r ≤ 1) (hc : c < r) :
    1 < win p r c k := by
  rw [invade]
  exact lt_of_lt_of_le hc (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr) (pow_nonneg hp k)))

theorem spread (p w : ℚ) (hp : 0 < p) (ht : p < 1) (hw : 1 < w) :
    p < p*w / (p*w + (1-p)) := by
  have h : 0 < 1-p := by linarith
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_pos (mul_pos hp h) (sub_pos.mpr hw)]

end ClockSeam

namespace ClockSeam

-- A reference and signed arm give two units to one of two unit-capacity stores.
def arm (s : Bool) : ℚ := if s then -1 else 1
def fill (x y : Bool) : ℚ :=
  min 1 ((power 1 (arm x) + power 1 (arm y))/2) +
  min 1 ((power 1 (-arm x) + power 1 (-arm y))/2)

theorem store (x y : Bool) : fill x y = if x = y then 1 else 2 := by
  cases x <;> cases y <;> norm_num [fill, power, arm]

-- Twice the extra harvest above one, for the inherited output comparison.
def harvest (x y : Bool) := 2 * (fill x y - 1)

theorem one_open (x y : Bool) : (harvest x y + harvest x (!y))/2 = 1 := by
  cases x <;> cases y <;> norm_num [harvest, store]

theorem contrast (x : Bool) : harvest x (!x) = 2 ∧ harvest x x = 0 := by
  cases x <;> norm_num [harvest, store]

end ClockSeam

namespace ClockSeam

-- Independent store draws between encounters, each with probability d.
theorem idle_balance (d u : ℚ) (hd : 0 < d)
    (h : u = (1-d)*(1+u)/2) : 1-u = 2*d/(1+d) := by
  rw [eq_div_iff (by positivity : 1+d ≠ 0)]
  nlinarith

theorem stochastic_gap (d : ℚ) (hd : 0 < d) (ht : d < 1) :
    1-(1-d)^2 - 2*d/(1+d) = d^2*(1-d)/(1+d) ∧
    0 < d^2*(1-d)/(1+d) := by
  constructor
  · have h : 1+d ≠ 0 := by positivity
    field_simp
    ring
  · have h : 0 < 1-d := by linarith
    positivity

-- Extra attainable harvest from selecting the older of two stores.
theorem older (s q : ℚ) (hs : 0 < s) (hq : q < 1) :
    1-s < 1-s*q := by nlinarith

end ClockSeam
