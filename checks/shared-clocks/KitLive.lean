import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Local relative phases, front selection and clock use in KIT_LIVE.md.
    The finite work table and population computation are checked externally. -/

namespace KitLive

-- On one edge d is the right phase minus the left, represented in [-1,1].
-- Only actual actions of these two endpoints are counted. Work in quarters.
inductive Link : ℤ → ℤ → ℤ → ℤ → ℤ → Prop where
  | start (d : ℤ) (lo : -1 ≤ d) (hi : d ≤ 1) : Link d d 0 0 0
  | left {a d l r w} : Link a d l r w → 0 ≤ d →
      Link a (d-1) (l+1) r (w + if d = 0 then 4 else 1)
  | right {a d l r w} : Link a d l r w → d ≤ 0 →
      Link a (d+1) l (r+1) (w + if d = 0 then 4 else 1)

theorem conservation {a d l r w : ℤ} (h : Link a d l r w) :
    -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ d ∧ d ≤ 1 ∧ d = a+r-l ∧
    2*w - 5*(l+r) = 3*((if d = 0 then 0 else 1) - (if a = 0 then 0 else 1)) := by
  induction h with
  | start => simp_all
  | left _ _ ih => split_ifs at * <;> omega
  | right _ _ ih => split_ifs at * <;> omega

theorem count_band {a d l r w : ℤ} (h : Link a d l r w) :
    -2 ≤ r-l ∧ r-l ≤ 2 := by
  have h' := conservation h
  omega

-- From equal phases a site with minimum action count passes every base gate.
-- A tie-breaking priority can then choose within the minimal sites.
theorem minimal_ready {d l r w : ℤ} (h : Link 0 d l r w) :
    (l ≤ r → 0 ≤ d) ∧ (r ≤ l → d ≤ 0) := by
  have hh := conservation h
  omega

-- Each completed paired exchange advances exactly one private digit.
-- Two different initial digits must choose different first movers at
-- some subsequent return. The claim concerns the order within a count.
theorem rotor_separates (p a b : ℕ) (ha : a < p) (hb : b < p) (ne : a ≠ b) :
    ∃ k < p, ((a+k) % p = 0) ≠ ((b+k) % p = 0) := by
  have first {x y : ℕ} (lt : x < y) (hy : y < p) :
      ∃ k < p, (x+k) % p ≠ 0 ∧ (y+k) % p = 0 := by
    refine ⟨p-y, by omega, ?_, ?_⟩
    · rw [Nat.mod_eq_of_lt (show x+(p-y) < p by omega)]
      omega
    · rw [show y+(p-y) = p by omega, Nat.mod_self]
  rcases lt_or_gt_of_ne ne with ab | ba
  · obtain ⟨k,hk,n,z⟩ := first ab hb
    exact ⟨k,hk,fun e => n (e.mpr z)⟩
  · obtain ⟨k,hk,n,z⟩ := first ba ha
    exact ⟨k,hk,fun e => n (e.mp z)⟩

-- A blocked boundary at every site would propagate a strict slope forever.
-- x is the lift of the periodic list of residues, not a global height.
theorem ring_live (n : ℕ) (hn3 : ¬ 3 ∣ (n : ℤ))
    (x d : ℕ → ℤ) (period : ∀ i, x (i+n) = x i)
    (size : ∀ i, -1 ≤ d i ∧ d i ≤ 1)
    (residue : ∀ i, 3 ∣ (x (i+1) - x i - d i)) :
    ∃ i, d i ≤ 0 ∧ 0 ≤ d (i+1) := by
  have cannot (i : ℕ) (s : ℤ) (hs : s = -1 ∨ s = 1)
      (run : ∀ k, d (i+k) = s) : False := by
    have h (k : ℕ) : 3 ∣ (x (i+k) - x i - k*s) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have a := residue (i+k)
        rw [run k] at a
        have v := dvd_add ih a
        rw [Nat.cast_succ, ← Nat.add_assoc]
        convert v using 1
        ring
    have f := h n
    rw [period] at f
    rcases hs with rfl | rfl <;> simp at f <;> exact hn3 f
  by_contra bad
  by_cases all : ∀ i, 0 < d i
  · exact cannot 0 1 (Or.inr rfl) (fun k => by have := size (0+k); have := all (0+k); omega)
  push Not at all
  obtain ⟨i, hi⟩ := all
  have step (j : ℕ) (h : d j ≤ 0) : d (j+1) = -1 := by
    have h' : ¬ 0 ≤ d (j+1) := fun h'' => bad ⟨j,h,h''⟩
    have := size (j+1)
    omega
  apply cannot (i+1) (-1) (Or.inl rfl)
  intro k
  induction k with
  | zero => exact step i hi
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact step _ (by omega)

-- The mixed contact preserves the one-third probability that E is behind.
-- Entries are probabilities of equal, E ahead, E behind, respectively.
theorem mixed_step (p q r : ℚ) (total : p+q+r = 1) (hr : r = 1/3) :
    (p+q)/2 = 1/3 ∧ q/2+r = 2/3-p/2 ∧
    (p/2+q/8+r/4) - (p/2+q/8) = 1/12 := by
  constructor
  · linarith
  constructor <;> linarith

def same (t : ℚ) := 1/4 + t/(8*(1+t))
def mixed (t : ℚ) := 1/4 - (1-t)/(12*(2+t))

-- Discounted occupancy at the prize packet, from independent starting phases.
-- Equal phases next occur exactly when they differ now in the Y/Y pairing.
theorem same_receipt (p t : ℚ) (ht : 0 ≤ t)
    (flow : p = (1-t)/3 + t*(1-p)) :
    p/2 + (1-p)/8 = same t := by
  have pos : 0 < 1+t := by linarith
  unfold same
  field_simp
  linarith

-- With E on the left, only half the E-ahead contests restore equal phases.
theorem mixed_receipts (p q r t : ℚ) (ht : 0 ≤ t)
    (total : p+q+r = 1) (hr : r = 1/3)
    (flow : p = (1-t)/3 + t*(q/2+r)) :
    p/2 + q/8 = mixed t ∧ p/2 + q/8 + r/4 = mixed t + 1/12 := by
  have pos : 0 < 2+t := by linarith
  have a : p/2 + q/8 = mixed t := by
    unfold mixed
    field_simp
    linarith [congrArg (fun x : ℚ => t*x) total, congrArg (fun x : ℚ => t*x) hr]
  exact ⟨a, by linarith⟩

-- With a two-packet cap and a fair choice of the paying packet.
theorem short_front (u : ℚ) :
    (1+2*u)*((5:ℚ)/16-1/4) + 23/96 - 31/96 > 0 ↔ 1 < 6*u := by
  constructor <;> intro h <;> linarith

theorem well_mixed_loss (t : ℚ) (ht : 0 ≤ t) (h1 : t < 1) :
    mixed t < 1/4 ∧ same t < mixed t + 1/12 := by
  unfold same mixed
  have h2 : 0 < 2+t := by linarith
  have h3 : 0 < 1+t := by linarith
  constructor
  · exact sub_lt_self _ (div_pos (by linarith) (by linarith))
  · field_simp
    nlinarith

-- twice the edge donor's expected work, plus the potential inside donor
def front (a b u : ℚ) := a+b+2*u*a

theorem spread (t u : ℚ) (ht : 0 ≤ t) :
    front (1/4) (mixed t + 1/12) u < front (same t) (mixed t) u ↔
    2 < (1+6*u)*t := by
  have pos : 0 < 1+t := by linarith
  unfold front same
  field_simp
  constructor <;> intro h <;> linarith

theorem lone_loses (t u : ℚ) (ht : 0 ≤ t) (h1 : t < 1) (hu : u ≤ 1) :
    2*mixed t < (1-u)*(mixed t + 1/12 + 1/4) + 2*u*(1/4) := by
  have hm := (well_mixed_loss t ht h1).1
  have lo : 1/6 ≤ mixed t := by
    unfold mixed
    have hp : 0 < 2+t := by linarith
    field_simp
    linarith
  linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr lo)]

-- A lower transition table and a lower column can be composed safely.
theorem lower_step {ι : Type} (s : Finset ι) (a b x y : ι → ℚ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) :
    ∑ i ∈ s, a i * x i ≤ ∑ i ∈ s, b i * y i :=
  Finset.sum_le_sum (fun i _ => mul_le_mul (hab i) (hxy i) (hx i) ((ha i).trans (hab i)))

end KitLive
