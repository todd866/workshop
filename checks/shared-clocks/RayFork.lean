import Mathlib

/- Signed contacts, shared rotations and local replacement.
See CLOCK_RAY_FORK.md for the mechanics and the finite graph audit. -/
namespace RayFork
noncomputable section

inductive Rule where
  | R | M | L | H

open Rule

def choice (t : Rule) (a : ℝ) : ℝ :=
  match t with
  | R => -a
  | M => a
  | L => -1
  | H => 1

def bias : Rule → ℝ
  | R | M => 0
  | L => -1
  | H => 1

def scatter : Rule → ℝ
  | R => 4
  | M => 16
  | L | H => 9

def offset (t : Rule) (a : ℝ) := 3*a + choice t a

/-- Recursively average the squared total over all independent fair signs. -/
def squareMean : List Rule → ℝ → ℝ
  | [], x => x^2
  | t :: ts, x => (squareMean ts (x + offset t (-1)) +
                    squareMean ts (x + offset t 1))/2

theorem fair_inputs (ts : List Rule) (x : ℝ) :
    squareMean ts x = (ts.map scatter).sum + (x + (ts.map bias).sum)^2 := by
  induction ts generalizing x with
  | nil => simp [squareMean]
  | cons t ts ih =>
    rw [squareMean, ih, ih]
    cases t <;> simp [offset, choice, bias, scatter] <;> ring

/-- Laboratory energy less final rotation, with S twice total speed excess. -/
theorem frame (m u s : ℝ) (hm : 0 < m) :
    (3*m*u^2/2 + u*s/2 + 5*m/4) - 3*m*(u+s/(6*m))^2/2 =
    5*m/4 - s^2/(24*m) := by
  field_simp
  ring

theorem joining (m n u v : ℝ) (hm : 0 < m) (hn : 0 < n) :
    3*m*u^2/2 + 3*n*v^2/2 - 3*(m+n)*((m*u+n*v)/(m+n))^2/2 =
    3*m*n/(2*(m+n))*(u-v)^2 := by
  have h : 0 < m+n := by positivity
  field_simp
  ring

/-- Total net credit for a connected block of m stations. -/
def net (m v d r : ℝ) := 5*m/4 - (v + d^2)/(24*m) - (m-1)/12 - r/32

def best (m : ℝ) := net m (4*m) 0 m

theorem one_more_link (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    best (m+n) - (best m + best n) = 1/12 := by
  have h : 0 < m+n := by positivity
  unfold best net
  field_simp
  ring

theorem component_gap (m l f : ℝ) (hm : 0 < m) (hu : m ≤ 4)
    (hl : 0 ≤ l) (hf : 0 ≤ f) (h : 0 < l + f) (d : ℝ) :
    net m (4*m+12*l+5*f) d (m-f) < best m := by
  unfold best net
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hu hf, sq_nonneg d]

def bid (p individual mean : ℝ) := (1-p)*individual + p*mean

theorem split_credit (p i j k l : ℝ) :
    let w := (i+j+k+l)/4
    bid p i w + bid p j w + bid p k w + bid p l w = i+j+k+l := by
  unfold bid
  ring

theorem cash_change (p i j m n : ℝ) :
    bid p j n - bid p i m = bid p (j-i) (n-m) := by
  unfold bid
  ring

theorem above_cut (p i w : ℝ) (hp : 8/9 < p) (hu : p ≤ 1)
    (hw : 0 < w) (hi : 0 ≤ i+8*w) : 0 < bid p i w := by
  have a : 0 ≤ (1-p)*(i+8*w) := mul_nonneg (by linarith) hi
  have b : 0 < (9*p-8)*w := mul_pos (by linarith) hw
  unfold bid
  linarith

def share (v d : ℝ) := 5/4 - (v+d^2)/384 - 1/16

theorem selfish :
    share 21 1 - (share 16 0 - 1/32) = 1/64 ∧
    (net 4 21 1 3 - best 4)/4 = -1/128 := by
  norm_num [share, net, best]

theorem keep_cut (p : ℝ) :
    bid p (1/64) (-1/128) ≤ 0 ↔ 2/3 ≤ p := by
  unfold bid
  constructor <;> intro h <;> linarith

theorem repair :
    share 31 1 - 1/32 - share 36 0 = -1/48 ∧
    (net 4 31 1 1 - net 4 36 0 0)/4 = 1/384 := by
  norm_num [share, net]

theorem escape_cut (p : ℝ) :
    0 < bid p (-1/48) (1/384) ↔ 8/9 < p := by
  unfold bid
  constructor <;> intro h <;> linarith

theorem four_station_rates :
    best 4/4 = 107/96 ∧ net 4 36 0 0/4 = 35/32 := by
  norm_num [best, net]

theorem path_bound {α : Type} (rank : α → ℕ) (step : α → α → Prop)
    (decreases : ∀ a b, step a b → rank b < rank a)
    (a : α) (xs : List α) (h : List.IsChain step (a :: xs)) :
    xs.length ≤ rank a := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih =>
    rw [List.isChain_cons_cons] at h
    have := decreases a b h.1
    have hb := ih b h.2
    simp only [List.length_cons]
    omega

theorem local_shift (z d : ℝ) (hz : |z| ≤ 2/10000) (hd : |d| ≤ 1) :
    |3*z^2/2 + z*d/2| ≤ 6*(1/10000)^2 + 1/10000 := by
  have h₁ : |z*d| ≤ 2/10000 := by
    rw [abs_mul]
    simpa using mul_le_mul hz hd (abs_nonneg d) (by norm_num : (0:ℝ) ≤ 2/10000)
  have h₂ : z^2 ≤ (2/10000)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [abs_le] at h₁ ⊢
  constructor <;> nlinarith [sq_nonneg z]

theorem margin (x y g : ℝ)
    (hx : |x| ≤ 6*(1/10000)^2 + 1/10000)
    (hy : |y| ≤ 6*(1/10000)^2 + 1/10000)
    (hg : 1/3840 ≤ g) : 0 < g + y - x := by
  rw [abs_le] at hx hy
  linarith

theorem detuned_defection :
    bid (9/10) (1/64) (-1/128) + (1/20)/8 = 1/1280 := by
  norm_num [bid]

end
end RayFork
