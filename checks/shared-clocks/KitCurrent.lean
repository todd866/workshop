import KitEcho
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A ring of local records powered by the two-contact echo. See KIT_CURRENT.md.
The finite stochastic argument lives in the note. These are its local gates,
conservation law, boundary estimates and algebraic bounds. -/
namespace KitCurrent
open scoped BigOperators

-- An excess pulse has to come from a delivered packet. Work units are doubled.
def code (s : Bool) : ℕ := if s then 81 else 145
def sign (s : Bool) : ℤ := if s then 1 else -1
def motor (s t : Bool) : ℤ :=
  if 4 < KitEcho.gift (code s) (code t) 0 then sign s else 0

theorem coupling :
    ∀ s t : Bool,
      KitEcho.gift (code s) (code t) 0 = KitEcho.gift (code t) (code s) 1 ∧
      2 * motor s t = sign s + sign t := by decide +kernel

theorem tolerance (c : ℝ) (h : 49/50 ≤ c) :
    2 < 3*((1+c)/2) ∧ 3*((1-c)/2) < 2 := by constructor <;> linarith

-- The reservoir bit is spent on the directed transition. Rewind with its
-- outgoing value, not another freshly prepared bit.
def gate : Bool × Bool × Bool → Bool × Bool × Bool
  | (true,false,true) => (false,true,false)
  | (false,true,false) => (true,false,true)
  | a => a

theorem reversible : ∀ a, gate (gate a) = a := by decide
theorem intact : ∀ a, (gate a).1.toNat + (gate a).2.1.toNat =
    a.1.toNat + a.2.1.toNat := by decide

variable {I : Type} [Fintype I]

theorem majority (next : Equiv.Perm I) (s : I → Bool) :
    (∑ i, motor (s i) (s (next i))) = ∑ i, sign (s i) := by
  have h := Equiv.sum_comp next (fun i => sign (s i))
  have k : 2 * (∑ i, motor (s i) (s (next i))) =
      ∑ i, (sign (s i) + sign (s (next i))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (coupling _ _).2
  rw [Finset.sum_add_distrib, h] at k
  omega

-- Each interval inventory lies between zero and its length, regardless
-- of the ordering or rates of moves outside the interval.
theorem counts (a b J : ℕ → ℤ) (k : ℕ)
    (h : ∀ i, b i - a i = J i - J (i+1)) :
    ∑ i ∈ Finset.range k, (b i-a i) = J 0 - J k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, h k]; ring

theorem bounded (a b J : ℕ → ℤ) (k : ℕ)
    (h : ∀ i, b i - a i = J i - J (i+1))
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    -(k:ℤ) ≤ J 0 - J k ∧ J 0 - J k ≤ (k:ℤ) := by
  rw [← counts a b J k h]
  have lo := Finset.sum_le_sum (s := Finset.range k) (f := fun _ => (-1:ℤ))
    (g := fun i => b i-a i) (fun i _ => by have := ha i; have := hb i; omega)
  have hi := Finset.sum_le_sum (s := Finset.range k) (f := fun i => b i-a i)
    (g := fun _ => (1:ℤ)) (fun i _ => by have := ha i; have := hb i; omega)
  simpa using And.intro lo hi

-- For a reflecting comparison chain or a boundary reservoir, extra right
-- entries cannot reduce the integrated current. Heights count net crossings.
theorem right_order (a b c A B C : ℤ) (ha : a ≤ A) (hc : c ≤ C)
    (h : a-b = 1 ∧ b-c = 0) (h' : A-B ≤ 1 ∧ 0 ≤ B-C)
    (eq : b = B) : A-B = 1 ∧ B-C = 0 := by omega

theorem left_order (a b c A B C : ℤ) (ha : a ≤ A) (hc : c ≤ C)
    (h : A-B = 0 ∧ B-C = 1) (h' : 0 ≤ a-b ∧ b-c ≤ 1)
    (eq : b = B) : a-b = 0 ∧ b-c = 1 := by omega

-- In an open adverse block let Z_i = R^(number of holes through i).
-- The next identity telescopes the drift of the sum of prefix weights.
theorem local_drift (x y z R : ℝ) (hy : y = 0 ∨ y = 1)
    (hr : 0 < R) :
    (R-1)*z*x*(1-y) + R*(1/R-1)*z*(1-x)*y =
    (R-1)*(z*x - (if y = 1 then z else z*R)*y) := by
  rcases hy with rfl|rfl <;> norm_num <;> field_simp; ring

theorem telescope (u : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, (u i-u (i+1)) = u 0-u m := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

theorem drift_bound (R head tail loss : ℝ) (hR : 1 < R) (h : head ≤ 1)
    (hl : 0 ≤ loss) (balance : (R-1)*(head-tail) - loss = 0) : tail ≤ 1 := by
  apply le_trans _ h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hR)
  linarith

-- Counts at a fixed filling level have equal stationary up and down flux.
-- The two weighted tails control the total through-current.
theorem barrier (f a b : I → ℝ) (t : ℝ)
    (hf : ∀ i, 0 ≤ f i) (ha : ∀ i, 0 < a i) (ht : 0 < t)
    (hab : ∀ i, a i*b i = t^2)
    (left : ∑ i, a i*f i ≤ 1) (right : ∑ i, b i*f i ≤ 1) :
    ∑ i, f i ≤ 1/t := by
  have aux (i : I) : 2*t*f i ≤ a i*f i + b i*f i := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hf i)
    apply le_of_mul_le_mul_left _ (ha i)
    nlinarith [hab i, sq_nonneg (a i-t)]
  have all := Finset.sum_le_sum (s := Finset.univ) (fun i _ => aux i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at all
  rw [le_div_iff₀ ht]
  linarith

-- Summing discrepancies along a finite path of adjacent swaps.
theorem transport (a b p q e : ℝ) (hq : 1 ≤ q) (he : 0 ≤ e)
    (h : |p*a-q*b| ≤ e) : |b-p/q*a| ≤ e := by
  have hq' : 0 < q := by linarith
  have h' : b-p/q*a = -(p*a-q*b)/q := by field_simp; ring
  rw [h',abs_div,abs_neg,abs_of_pos hq',div_le_iff₀ hq']
  nlinarith

-- m is the sum of mixed-window probabilities. A is the sum of 10
-- endpoint probabilities, E the sum of local absolute discrepancies.
theorem window (m A E B : ℝ) (hb : 0 ≤ B)
    (h₁ : m ≤ B*(A+E)) (h₂ : A ≤ B*E) : m ≤ B*(B+1)*E := by
  apply le_trans h₁
  linarith [mul_le_mul_of_nonneg_left h₂ hb]

theorem lower (m E C V D : ℝ) (hm : 1 ≤ m)
    (h₁ : m ≤ C*E) (h₂ : 2*E^2 ≤ V*m*D) :
    2 ≤ C^2*V*D := by
  have ms : m^2 ≤ (C*E)^2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_left h₂ (sq_nonneg C)
  apply le_of_mul_le_mul_left _ (by show 0 < m; linarith)
  nlinarith only [ms,hh,show m ≤ m^2 by nlinarith]

theorem edge_entropy (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    0 ≤ (p-q)*(Real.log p-Real.log q) ∧
    ((p-q)*(Real.log p-Real.log q) = 0 ↔ p = q) := by
  rcases lt_trichotomy p q with h|h|h
  · have t := mul_pos_of_neg_of_neg (sub_neg.mpr h)
      (sub_neg.mpr (Real.log_lt_log hp h))
    exact ⟨t.le, iff_of_false t.ne' h.ne⟩
  · simp [h]
  · have t := mul_pos (sub_pos.mpr h) (sub_pos.mpr (Real.log_lt_log hq h))
    exact ⟨t.le, iff_of_false t.ne' h.ne'⟩

-- Stationarity on the full configuration space cancels any state potential.
theorem cancel {V : Type} [Fintype V] [DecidableEq V]
    (a b : I → V) (j : I → ℝ) (g : V → ℝ) (l : I → ℝ)
    (balance : ∀ v, (∑ i, if a i = v then j i else 0) =
                    ∑ i, if b i = v then j i else 0) :
    ∑ i, j i * (g (a i)-g (b i)+l i) = ∑ i, j i*l i := by
  have h (c : I → V) :
      ∑ v, (∑ i, if c i = v then j i else 0)*g v = ∑ i, j i * g (c i) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp
  have e : ∑ i, j i*g (a i) = ∑ i, j i*g (b i) := by
    rw [← h a, ← h b]
    simp_rw [balance]
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,e,sub_self,zero_add]

-- One carrier, unit background and extra rate one. A block carries
-- z_left = (a+b*z_right)/p and sum z = (d+e*z_right)/p.
structure Block where
  a : ℕ
  b : ℕ
  d : ℕ
  e : ℕ
  p : ℕ

def empty : Block := ⟨0,1,0,0,1⟩
def join (x y : Block) : Block :=
  ⟨x.a*y.p + x.b*y.a, x.b*y.b,
   x.d*y.p + x.e*y.a + x.p*y.d, x.e*y.b + x.p*y.e, x.p*y.p⟩

def chain : ℕ → Block → Block
  | 0, _ => empty
  | k+1, x => join x (chain k x)

-- For a run of 'plus' of length seven and a 'minus' run of length j+1,
-- count six ++, one +-, j --, one -+ bond in that order.
def unit (p q : ℕ) : Block := ⟨1,q,1,q,p⟩
def runBlock (j : ℕ) := join (chain 6 (unit 2 1))
  (join (unit 1 1) (join (chain j (unit 1 2)) (unit 1 1)))

def fast := chain 32 (runBlock 3)
def slow := join (chain 31 (runBlock 2)) (runBlock 34)

def size (x : Block) := x.d*(x.p-x.b)+x.e*x.a

set_option maxHeartbeats 2500000 in
theorem ratio :
    slow.p = fast.p ∧ slow.b = fast.b ∧ fast.b < fast.p ∧
    68047732 * size fast < size slow ∧ size slow < 68047733 * size fast := by
  decide +kernel

-- Affine equations before clearing denominators. All coefficients
-- may be integers; z and s are real. No normalization is assumed here.
def sectionLaw (u : Block) (x y s : ℝ) : Prop :=
  (u.p:ℝ)*x = u.a+u.b*y ∧ (u.p:ℝ)*s = u.d+u.e*y

theorem join_ok (u v : Block) (x y z s t : ℝ)
    (h : sectionLaw u x y s) (k : sectionLaw v y z t) :
    sectionLaw (join u v) x z (s+t) := by
  simp only [sectionLaw, join]
  push_cast
  constructor
  · linear_combination (v.p:ℝ)*h.1 + (u.b:ℝ)*k.1
  · linear_combination (v.p:ℝ)*h.2 + (u.e:ℝ)*k.1 + (u.p:ℝ)*k.2

theorem closure (u : Block) (x s : ℝ)
    (hp : u.b ≤ u.p) (h : sectionLaw u x x s) :
    (u.p:ℝ)*(u.p-u.b)*s = size u := by
  unfold size
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hp,Nat.cast_mul]
  linear_combination ((u.p:ℝ)-u.b)*h.2 + (u.e:ℝ)*h.1

-- One independent local test per habitat. Scores -1,0,1 consume, keep,
-- or add a unit to the emitted work account. Zero and two units settle
-- a ticket deterministically, one gives a fair draw.
theorem contest (a b : ℝ) :
    let p := 1/2+a/4
    let q := 1/2+b/4
    p*(1-q)+(p*q+(1-p)*(1-q))/2 = 1/2+(a-b)/8 := by
  dsimp
  ring

end KitCurrent
