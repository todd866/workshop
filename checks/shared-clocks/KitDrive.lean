import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! KIT_DRIVE.md. Local motor windows, the five-event nucleation witness,
surviving-edge bounds, and a conditional sweep argument. No random scheduler. -/
namespace KitDrive

-- Signed starting gap d (right minus left) and net right moves j.
-- A wrong wrap leaves a depleted unequal link. Another use cannot survive.
inductive Live (d : ℤ) : ℤ → ℤ → Bool → Prop
  | start : Live d 0 d false
  | normal {j g e : ℤ} : Live d j g false → -1 ≤ g+e → g+e ≤ 1 →
      Live d (j+e) (g+e) false
  | wrap {j g e : ℤ} : Live d j g false → -1 ≤ e → e ≤ 1 →
      Live d (j+e) (-(g)) true

theorem imbalance {d j g : ℤ} {done : Bool} (lo : -1 ≤ d) (hi : d ≤ 1)
    (h : Live d j g done) :
    -3 ≤ j ∧ j ≤ 3 ∧ (done = false → -1 ≤ g ∧ g ≤ 1 ∧ g = d+j) := by
  induction h with
  | start => simp; omega
  | normal _ hl hh ih =>
    obtain ⟨_,_,z⟩ := ih
    specialize z rfl
    exact ⟨by omega, by omega, fun _ => ⟨hl,hh,by omega⟩⟩
  | wrap _ hl hh ih =>
    obtain ⟨_,_,z⟩ := ih
    specialize z rfl
    exact ⟨by omega, by omega, by simp⟩

theorem no_two_lows {cost reserve : ℕ} (hc : 12 ≤ cost) (hr : reserve ≤ 6) :
    reserve+8-cost+8 < cost := by omega

theorem affordable {cost reserve : ℕ} (hc : cost ≤ 14) :
    12 + cost + 6 ≤ reserve + 32 := by omega

-- A finite path cannot have every vertex waiting. The endpoints cannot
-- point outward. A site pointing right forces its neighbour to do so too.
theorem path_free (right left : ℕ → Prop) (m : ℕ)
    (lo : ¬ left 0) (hi : ¬ right m)
    (single : ∀ i < m, right i → ¬ left (i+1)) :
    ∃ i ≤ m, ¬ left i ∧ ¬ right i := by
  by_contra bad
  have blocked : ∀ i ≤ m, ¬ left i → right i := by
    intro i h hl
    by_contra hr
    exact bad ⟨i,h,hl,hr⟩
  have allRight : ∀ i ≤ m, right i := by
    intro i
    induction i with
    | zero => exact fun h => blocked 0 h lo
    | succ i ih =>
      intro h
      exact blocked (i+1) h (single i h (ih (by omega)))
  exact hi (allRight m le_rfl)

theorem path_bound (moves : ℕ → ℕ) (m : ℕ)
    (side : ∀ i < m, moves (i+1) ≤ moves i+3) :
    moves m ≤ moves 0+3*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    specialize ih (fun i hi => side i (by omega))
    have := side m (by omega)
    omega

-- During a hold charge each site only until it disconnects. The extra one
-- allows for the last move that breaks its connection.
theorem hold_exhausted {n K : ℕ} (count : Fin n → ℕ)
    (pay : K ≤ ∑ i, count i) (bound : ∀ i, count i ≤ 3*n+1)
    (long : n*(3*n+1) < K) : False := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

-- If the boundary still has at most Q+2 moves, all counts in the component
-- are bounded. Charge one accepted move per full sweep.
theorem frontier_exhausted {n K Q : ℕ} (count : Fin n → ℕ)
    (pay : K ≤ ∑ i, count i) (bound : ∀ i, count i ≤ Q+2+3*n)
    (long : n*(Q+2+3*n) < K) : False := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

theorem all_slots (n : ℕ) (y : ℕ → ℕ) (seed : 0 < y 0)
    (step : ∀ i < n, min n (y i + 1) ≤ y (i+1)) : n ≤ y n := by
  have h : ∀ i ≤ n, min n (i+1) ≤ y i := by
    intro i
    induction i with
    | zero => intro; omega
    | succ i ih =>
      intro hi
      have := step i hi
      specialize ih (by omega)
      omega
  simpa using h n le_rfl

-- One slow turn, local time scaled so that the shutter search takes one.
theorem price_windows {z P : ℝ} (hz : 1/16 < z) (hz' : z < 1/8)
    (hp : 64 ≤ P) (hp' : P ≤ 80) :
    8 < (1/4-z)*P ∧ (1/4-z)*P < 15 ∧ 24 < (1/2-z)*P := by
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem seed_window {p q z u : ℝ}
    (hp : 1 ≤ p) (hp' : p ≤ 21/20) (hq : 4 ≤ q) (hq' : q ≤ 21/5)
    (hz : 0 < z) (hz' : z < 1/3) (hu : 5/8 < u) (hu' : u < 11/16) :
    (z+2)*p + 1/20 < u*q ∧ u*q + 9/80 < (z+3)*p ∧
    (z+3)*p < 7/2 ∧ 7/2 < (u+1)*q := by
  have h1 : (z+2)*p < 49/20 := by nlinarith
  have h2 : 5/2 < u*q := by nlinarith
  have h3 : u*q < 231/80 := by nlinarith
  have h4 : 3 < (z+3)*p := by nlinarith
  constructor
  · linarith
  exact ⟨by linarith, by nlinarith, by nlinarith⟩

theorem seed_probability :
    (1/4 : ℝ) * (1/3) * (1/16) * (15/32)^4 * (7/32)^2 * (1/27) =
      30625 / 68719476736 := by norm_num

-- Seed replay for the only contacts used. All start cold. Low-then-low
-- cannot pay the base bill. No bootstrapped job is activated on a high.
inductive Slot where
  | cold (waitL waitR : Bool)
  | low
  | used
  | vacant
  deriving DecidableEq, Repr

open Slot

def first (s : Slot) (right tie : Bool) : Slot × Option Bool :=
  match s with
  | cold a b => if tie then (used, some (if right then b else a)) else (low, none)
  | low => if tie then (used, none) else (vacant, none)
  | t => (t, none)

def install (prior after : Slot) (donor : Option Bool) (flipFar : Bool) : Slot :=
  match prior, donor with
  | vacant, some y => cold (if flipFar then !y else y) y
  | _, _ => after

structure Chain where
  w : Fin 3
  v : Fin 3
  a : Slot
  b : Slot
  c : Slot
  deriving DecidableEq, Repr

-- Guards have phase zero. The firing site may only buy to its left on
-- this witness. A reverse purchase never has a vacant target and donor.
def fire (s : Chain) (atW : Bool) : Chain :=
  if atW then
    let (a,_) := first s.a true (s.w == 0)
    let (b,y) := first s.b false (s.w == s.v)
    ⟨s.w+1,s.v,install s.a a y false,b,s.c⟩
  else
    let (b,_) := first s.b true (s.w == s.v)
    let (c,y) := first s.c false (s.v == 0)
    ⟨s.w,s.v+1,s.a,install s.b b y true,c⟩

def start : Chain := ⟨1,0,cold false false,cold false false,cold false false⟩
def prep := fire (fire (fire start true) true) true

theorem rooms : prep = ⟨1,0,vacant,vacant,cold false false⟩ := by decide
theorem mutation : fire prep false = ⟨1,1,vacant,cold true false,used⟩ := by decide
theorem faithful : (fire (fire prep false) true).a = cold true true := by decide

-- A finite Fourier expansion supplies the mean and off-target bounds.
-- Strict separation suffices, so it only takes a finite resonance test.
theorem hits {ι : Type*} (inside : ι → Prop) {peak mean dc loss : ℝ}
    (outside : (∀ x, ¬ inside x) → mean ≤ peak)
    (estimate : dc - mean ≤ loss) (gap : loss < dc - peak) : ∃ x, inside x := by
  by_contra none
  have h := outside (fun x hx => none ⟨x,hx⟩)
  linarith

-- Common success or extinction from a recurring finite word, even with
-- arbitrary transitions before that occurrence. No distribution on inputs.
theorem resolves {S : Type*} (states : ℕ → S) (reachable finish : S → Prop)
    (persistent : ∀ k, finish (states k) → finish (states (k+1)))
    (image : S → S) (certificate : ∀ x, reachable x → finish (image x))
    (u v : ℕ) (start_ok : reachable (states u))
    (word : states (u+v) = image (states u)) :
    ∀ k ≥ u+v, finish (states k) := by
  have base : finish (states (u+v)) := word.symm ▸ certificate _ start_ok
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact base
  | succ j _ ih => exact persistent j ih

-- The low and high ports must pay different jobs. Fully equal phases send
-- nothing to the difference port, so a fixed finite balance cannot suffice.
theorem locked_limit {count left right stock : ℕ} (cost : 0 < left+right)
    (afford : count*(left+right) ≤ stock) : count ≤ stock := by
  exact (Nat.le_mul_of_pos_right count cost).trans afford

theorem strict_sale_cost : 20 ≤ 6+32-(12:ℕ)-6 ∧ 6+32-(13:ℕ)-6 < 20 := by decide

-- The ordered pairs of interior returns, summed over the 27 launches,
-- are supplied by the exact contact calculation. The two sellers are
-- independently drawn with probability p of permitting the copying change.
def total (p : ℝ) :=
  (1-p)^2*(836+144) + p*(1-p)*(4384+1518+836+144) + p^2*(3568+1423)

def represented (p : ℝ) := p*(1-p)*(1518+836) + p^2*(3568+1423)

theorem pooled_identity (p : ℝ) :
    represented p - p*total p = p*(1-p)*(1374-911*p) := by
  unfold total represented
  ring

theorem pooled_advantage {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    p*total p < represented p := by
  apply sub_pos.mp
  rw [pooled_identity]
  exact mul_pos (mul_pos hp (sub_pos.mpr hp')) (by linarith)

theorem within_pairs (p : ℝ) :
    p*(1-p)*((1518-4384)+(836-144))/2 = -1087*p*(1-p) := by ring

theorem between_pairs (p : ℝ) :
    p*(1-p)*((4384+1518)+(836+144))/2 + p^2*(3568+1423) - p*total p =
      p*(1-p)*(2461-911*p) := by unfold total; ring

-- A uniform bound on each losing type's earnings relative to its competitor
-- bounds its odds at the next draw. Pooled F/A, role 2 F/A, role 1 A/F.
theorem pool_factor {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (980*(1-p)+4528*p)/(2354*(1-p)+4991*p) ≤ 4528/4991 := by
  apply (div_le_iff₀ (by linarith : 0 < 2354*(1-p)+4991*p)).mpr
  linarith

theorem second_factor {x : ℝ} (hx : x ≤ 1) :
    144/(1518*(1-x)+1423*x) ≤ 144/1423 := by
  apply (div_le_iff₀ (by linarith : 0 < 1518*(1-x)+1423*x)).mpr
  linarith

theorem first_factor {y e : ℝ} (he : 0 < e) (hy : e ≤ y) (hi : y ≤ 1) :
    (836*(1-y)+3568*y)/(836*(1-y)+4384*y) ≤ 1-816*e/4384 ∧
    0 ≤ 1-816*e/4384 ∧ 1-816*e/4384 < 1 := by
  refine ⟨?_, by constructor <;> linarith⟩
  apply (div_le_iff₀ (by linarith : 0 < 836*(1-y)+4384*y)).mpr
  nlinarith [mul_nonneg he.le (sub_nonneg.mpr hi)]

theorem odds_vanish (u : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (low : ∀ k, 0 ≤ u k) (step : ∀ k, u (k+1) ≤ r*u k) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have bound : ∀ k, u k ≤ r^k*u 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (step k).trans (mul_le_mul_of_nonneg_left ih hr)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const (u 0)
  rw [zero_mul] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim low bound

end KitDrive
