import Mathlib

namespace ClockKit

-- Greedy has filled this port, so some other incident count is one behind.
-- The competitor must have room at its own port before a joint delivery.
theorem blocked_step (gmin g other joint singles localSingles : ℕ)
    (full : g = gmin + 1)
    (neighbor : other ≤ gmin + singles)
    (room : joint + localSingles ≤ other) :
    joint + 1 ≤ g + singles := by omega

theorem both_step (g j s : ℕ) (h : j ≤ g+s) : j+1 ≤ g+1+s := by omega

theorem solo_step (g j s : ℕ) (h : j ≤ g+s) : j ≤ g+(s+1) := by omega

-- A shared count lies between each completion count and its successor.
theorem skew (x y e : ℕ) (a : x ≤ e) (b : e ≤ x+1)
    (c : y ≤ e) (d : e ≤ y+1) : x ≤ y+1 ∧ y ≤ x+1 := by omega

theorem chain (x : ℕ → ℕ) (h : ∀ i, x i ≤ x (i+1)+1) (k : ℕ) :
    x 0 ≤ x k + k := by
  induction k with
  | zero => simp
  | succ k ih => have := h k; omega

theorem toll (m c j g s : ℚ) (cap : j ≤ g+(m-1)*s) (hc : c ≤ 2) :
    (2-c)*j + (1-c)*s ≤ (2-c)*g - ((m)*c-(2*m-1))*s := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr cap)]

theorem positive (m c : ℚ) (hm : 0 < m) (hc : 2-1/m < c) :
    0 < m*c-(2*m-1) := by
  have hp : 0 < m := hm
  have h : 2-c < 1/m := by linarith
  rw [lt_div_iff₀ hp] at h
  nlinarith

theorem kitPrefix (m c j g s leftover stock : ℚ)
    (cap : j ≤ g+(m-1)*s) (hc : c ≤ 2) (ha : 0 ≤ leftover) (hb : stock ≤ 2*m) :
    (2*j+s-leftover) - c*(j+s) ≤
      (2*g-stock) - c*g + 2*m - ((m)*c-(2*m-1))*s := by
  linarith [toll m c j g s cap hc]

end ClockKit

namespace ClockKit

-- Tree update at a single delivery to the left side of a cut.
theorem cut (u v a b : ℕ) (eq : u+b=v+a) : (u+1)+b=v+(a+1) := by omega

theorem transfer (u v a b j g : ℕ) (eq : u+b=v+a)
    (bound : j+a ≤ g+u) : j+b ≤ g+v := by omega

-- Rotate the coordinates after each pair of contacts.
abbrev Tri := ℤ × ℤ × ℤ
def hit (s : Tri) : Tri × ℕ :=
  if s.1 < 1 ∧ -1 < s.2.1 then ((s.1+1,s.2.1-1,s.2.2),1) else (s,0)
def turn (s : Tri) : Tri × ℕ :=
  let (x,a) := hit s
  let (y,b) := hit x
  ((y.2.1,y.2.2,y.1),a+b)
def block (s : Tri) : Tri × ℕ :=
  let (x,a) := turn s
  let (y,b) := turn x
  let (z,c) := turn y
  (z,a+b+c)

theorem transient : block (0,0,0) = ((-1,0,1),4) := by decide
theorem greedyCycle : block (-1,0,1) = ((-1,1,0),4) ∧
    block (-1,1,0) = ((-1,0,1),5) := by decide

theorem release : turn (0,0,0) = ((-1,0,1),1) ∧
    hit (-1,0,1) = ((0,-1,1),1) ∧ hit (0,-1,1) = ((0,-1,1),0) ∧
    turn (-1,1,1) = ((-1,1,1),2) := by decide

theorem steady : block (-1,1,1) = ((-1,1,1),6) := by decide
theorem gain (c : ℚ) (h : c < 2) : (9:ℚ)/12*(2-c) < 2-c := by linarith

end ClockKit
