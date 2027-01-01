import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two-opportunity test, perturbation margins and a certificate for every
prefix of the comparison word. The passage from rotations to this word and
the event protocol are described in KIT_PAYROLL.md. -/
namespace KitPayroll

theorem two_misses (x a b : ℝ) (hb : b < 1) :
    (x < a ∧ 1 + x - a < b) ↔ x < a + b - 1 := by
  constructor
  · rintro ⟨_, h⟩
    linarith
  · intro h
    constructor <;> linarith

theorem marginA (g y a b : ℝ) (lo : 4/7 ≤ g) (hi : g ≤ 6/7)
    (l : g - (1/14 + 228/10000) ≤ y) (u : y ≤ g + (1/14 + 228/10000))
    (ha : a ≤ 5/7 + 1/10000) (hb : b ≤ 5/7 + 1/10000) :
    0 ≤ y ∧ y < 1 ∧ a + b - 1 < y := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem marginB (g y a b : ℝ) (lo : 6/11 ≤ g) (hi : g ≤ 10/11)
    (l : g - (1/22 + 228/10000) ≤ y) (u : y ≤ g + (1/22 + 228/10000))
    (ha : a ≤ 8/11 + 1/10000) (hb : b ≤ 8/11 + 1/10000) :
    0 ≤ y ∧ y < 1 ∧ a + b - 1 < y := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

def pos (s : Fin 77) (n : ℕ) : Fin 77 := ⟨(s.val+n)%77, by omega⟩
def low (s : Fin 77) : ℕ := if s.val%7 < 4 ∧ (2*s.val)%11 < 6 then 0 else 5

def buffer (s : Fin 77) : ℕ := ([9,6,3,0,0,2,4,6,3,0,0,0,0,0,1,3,5,7,4,6,8,10,12,9,6,3,5,7,9,6,3,0,0,0,1,3,0,0,0,0,0,1,3,5,7,4,1,3,5,7,9,6,3,0,2,4,6,3,0,0,0,0,1,3,0,1,3,0,1,3,5,7,9,6,3,5,7] : List ℕ)[s.val]?.getD 0

def offset (s : Fin 77) : ℕ := ([2000,1735,1470,1205,1325,1445,1565,1685,1420,1155,1275,1395,1515,1635,1755,1875,1995,2115,1850,1970,2090,2210,2330,2065,1800,1535,1655,1775,1895,1630,1365,1100,1220,1340,1460,1580,1315,1435,1555,1675,1795,1915,2035,2155,2275,2010,1745,1865,1985,2105,2225,1960,1695,1430,1550,1670,1790,1525,1260,1380,1500,1620,1740,1860,1595,1715,1835,1570,1690,1810,1930,2050,2170,1905,1640,1760,1880] : List ℕ)[s.val]?.getD 0

set_option maxHeartbeats 4000000 in
theorem prices : ∀ s : Fin 77, buffer s ≤ 12 ∧
    buffer (pos s 1) + 3 ≤ buffer s + low s ∧
    77 * low s + offset s = 265 + offset (pos s 1) := by decide

def gross (s : Fin 77) : ℕ → ℕ
  | 0 => 0
  | n+1 => gross s n + low (pos s n)

theorem running (s : Fin 77) (n : ℕ) :
    3*n + buffer (pos s n) ≤ gross s n + buffer s ∧
    77 * gross s n + offset s = 265*n + offset (pos s n) := by
  induction n with
  | zero =>
    have h : pos s 0 = s := by ext; simp [pos, Nat.mod_eq_of_lt s.isLt]
    simp [gross, h]
  | succ n ih =>
    have h : pos s (n+1) = pos (pos s n) 1 := by
      apply Fin.ext
      simp only [pos]
      omega
    obtain ⟨_, h₁, h₂⟩ := prices (pos s n)
    rw [gross, h]
    omega

theorem solvent (s : Fin 77) (n income : ℕ) (h : gross s n ≤ income) :
    3*n ≤ income + 12 := by
  have hp := (prices s).1
  have hq := (running s n).1
  omega

theorem block (s : Fin 77) : gross s 77 = 265 := by
  have h : pos s 77 = s := by
    apply Fin.ext
    simp only [pos]
    omega
  have eq := (running s 77).2
  rw [h] at eq
  omega

theorem block_gain (s : Fin 77) (income : ℕ) (h : gross s 77 ≤ income) :
    3*77 + 34 ≤ income := by rw [block] at h; omega

theorem tight_word : gross 22 9 = 15 ∧ 3*9 = gross 22 9 + 12 := by decide

theorem installation : 3*25 + 25 + 4*5 + 12 = (132 : ℕ) := by decide

theorem funded (start a b c d : ℕ) (hs : 12 ≤ start)
    (ha : 265 ≤ a) (hb : 265 ≤ b) (hc : 265 ≤ c) (hd : 265 ≤ d) :
    132 + 12 + 3*308 ≤ start + a + b + c + d := by omega

-- In units of 1/154, starting at 13/14, the increments are 44 and 42.
def leads (inc k : ℕ) : Bool := (143 + k*inc)%154 + inc >= 154

def pays (inc j : ℕ) : Bool := leads inc (3*j) || leads inc (3*j+1)

-- End balance before offers, minimum, maximum, private A and partner receipts.
def ledger (inc : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (18,18,18,0,0)
  | j+1 =>
    let (cash, lo, hi, a, b) := ledger inc j
    let c := (cash + (if pays 44 j || pays inc j then 5 else 0)) - 3
    (c, min lo c, max hi c, a + (leads 44 (3*j+2)).toNat, b + (leads inc (3*j+2)).toNat)

-- Positive minima exclude any use of truncated subtraction.
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
theorem first_offer :
    ledger 44 118 = (4,2,26,34,34) ∧
    ledger 42 117 = (142,18,142,33,32) ∧
    ledger 42 118 = (144,18,144,34,32) := by decide

theorem opposite_selection (p : ℝ) (hp : p = 32 / (34 + 32)) :
    p < 1/2 ∧ (1 + 2*p)/6 = 65/198 ∧
    (3/2)*((1 + 2*p)/6 - 1/4) = 1/8 - 1/132 ∧
    1/4 < (1 + 2*p)/6 := by
  subst p
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end KitPayroll
