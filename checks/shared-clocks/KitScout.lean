import Mathlib.Logic.Relation
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Local cycle release. The transition law and the probabilistic argument
are given in KIT_SCOUT.md. In the path lemmas the natural number is a
position along the current claim, not a clock accessible at a site. -/
namespace KitScout
open Relation

variable {V : Type*}

def Live (wait : V → V → Prop) (p : ℕ → V) (n : ℕ) :=
  ∀ i < n, wait (p i) (p (i+1))

-- A pending head has not moved. Every other site on the path is already
-- vetoed. An unrelated action cannot invalidate any of the recorded arcs.
theorem still_live {wait after : V → V → Prop} {p : ℕ → V} {n : ℕ}
    (h : Live wait p n) (moved : V → Prop)
    (veto : ∀ u v, wait u v → ¬ moved u)
    (hold : ¬ moved (p n))
    (preserved : ∀ i < n, ¬ moved (p i) → ¬ moved (p (i+1)) →
      after (p i) (p (i+1))) : Live after p n := by
  intro i hi
  apply preserved i hi (veto _ _ (h i hi))
  rcases (show i+1 ≤ n from hi).eq_or_lt with e | lt
  · rwa [e]
  · exact veto _ _ (h _ lt)

theorem extend {wait : V → V → Prop} {p : ℕ → V} {n : ℕ}
    (h : Live wait p n) (arrow : wait (p n) (p (n+1))) :
    Live wait p (n+1) := by
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
  · exact arrow
  · exact h i lt

theorem frozen {wait : V → V → Prop} {p : ℕ → V} {n : ℕ}
    (h : Live wait p n) (close : wait (p n) (p 0))
    (moved : V → Prop) (veto : ∀ u v, wait u v → ¬ moved u) :
    ∀ i ≤ n, ¬ moved (p i) := by
  intro i hi
  rcases hi.eq_or_lt with rfl | lt
  · exact veto _ _ close
  · exact veto _ _ (h _ lt)

-- Opening an edge requires both endpoints to be unmarked. Hence distinct
-- active claims have different opening slots, even with reversed ports.
theorem root_match {Edge : Type*} (q : Edge → ℕ) (pos : ∀ e, 1 < q e)
    (cop : ∀ u v, u ≠ v → Nat.Coprime (q u) (q v)) : Function.Injective q := by
  intro u v same
  by_contra ne
  have g : Nat.gcd (q u) (q v) = 1 := cop u v ne
  rw [same, Nat.gcd_self] at g
  exact (pos v).ne' g

def Omit (A : V → V → Prop) (u v x y : V) :=
  A x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))

theorem along {p : ℕ → V} {A : V → V → Prop} {n : ℕ}
    (h : Live A p n) : ReflTransGen A (p 0) (p n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    exact (ih (fun i hi => h i (by omega))).tail (h n (by omega))

-- A simple claimed chain of length n at least two has two legal choices
-- at its tip. Prove the alternate route for each of them.
theorem bypass_close {p : ℕ → V} {A : V → V → Prop} {n : ℕ}
    (steps : Live A p n) (long : 2 ≤ n)
    (simple : ∀ i ≤ n, ∀ j ≤ n, p i = p j → i = j) :
    ReflTransGen (Omit A (p 0) (p n)) (p 0) (p n) := by
  apply along (p := p) (n := n)
  intro i hi
  refine ⟨steps i hi, ?_⟩
  rintro (⟨a, b⟩ | ⟨a, _⟩)
  · have e := simple i (by omega) 0 (by omega) a
    have f := simple (i+1) (by omega) n le_rfl b
    omega
  · have e := simple i (by omega) n le_rfl a
    omega

theorem bypass_entry {p : ℕ → V} {A : V → V → Prop} {n : ℕ}
    (steps : Live A p (n+1)) (close : A (p (n+1)) (p 0)) (long : 1 ≤ n)
    (simple : ∀ i ≤ n+1, ∀ j ≤ n+1, p i = p j → i = j) :
    ReflTransGen (Omit A (p n) (p (n+1))) (p (n+1)) (p n) := by
  refine ReflTransGen.head ⟨close, ?_⟩ (along (p := p) (n := n) ?_)
  · rintro (⟨a, _⟩ | ⟨_, b⟩)
    · have e := simple (n+1) le_rfl n (by omega) a
      omega
    · have e := simple 0 (by omega) n (by omega) b
      omega
  · intro i hi
    refine ⟨steps i (by omega), ?_⟩
    rintro (⟨a, _⟩ | ⟨a, _⟩)
    · have e := simple i (by omega) n (by omega) a
      omega
    · have e := simple i (by omega) (n+1) le_rfl a
      omega

theorem replace_walk {A B : V → V → Prop} {u v : V}
    (path : ReflTransGen A u v) (alt : ∀ x y, A x y → ReflTransGen B x y) :
    ReflTransGen B u v := by
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact ih.trans (alt _ _ e)

-- Each successful defence consumes a different incident slot.
theorem protection (left right D : ℕ) (l : left ≤ D) (r : right ≤ D)
    (hits : ℕ) (h : hits + 2 ≤ left + right) : hits ≤ 2*(D-1) := by
  omega

/- On a port-oriented ring the local rule reads and can rewrite all
three cells. A cyclic view chooses the centre. In the six-ring each
view and the opposite view are disjoint, even across the seam. -/
inductive Shift where
  | a | b | c

abbrev Triple (S : Type*) := S × S × S

variable {S : Type*}

def rotate (i : Shift) (x : Triple S) : Triple S :=
  match i with
  | .a => x
  | .b => (x.2.1, x.2.2, x.1)
  | .c => (x.2.2, x.1, x.2.1)

abbrev Six (S : Type*) := Triple S × Triple S

def view (i : Shift) (x : Six S) : Six S :=
  let (a,b,c) := x.1
  let (d,e,f) := x.2
  match i with
  | .a => x
  | .b => ((b,c,d), (e,f,a))
  | .c => ((c,d,e), (f,a,b))

def put (i : Shift) (x : Six S) : Six S :=
  let (a,b,c) := x.1
  let (d,e,f) := x.2
  match i with
  | .a => x
  | .b => ((f,a,b), (c,d,e))
  | .c => ((e,f,a), (b,c,d))

theorem views (i : Shift) (x : Six S) : view i (put i x) = x := by
  cases i <;> rfl

theorem repeated (i : Shift) (x : Triple S) :
    view i (x,x) = (rotate i x, rotate i x) := by
  cases i <;> rfl

def Short (R : Triple S → Triple S → Prop) (x y : Triple S) : Prop :=
  ∃ i, R (rotate i x) (rotate i y)

def Long (R : Triple S → Triple S → Prop) (x y : Six S) : Prop :=
  ∃ i, (R (view i x).1 (view i y).1 ∧ (view i x).2 = (view i y).2) ∨
       (R (view i x).2 (view i y).2 ∧ (view i x).1 = (view i y).1)

variable {R : Triple S → Triple S → Prop} {x y : Triple S}

theorem double_step (h : Short R x y) :
    ∃ z, Long R (x,x) z ∧ Long R z (y,y) := by
  obtain ⟨i, e⟩ := h
  refine ⟨put i (rotate i y, rotate i x), ⟨i, Or.inl ?_⟩, ⟨i, Or.inr ?_⟩⟩
  · rw [views, repeated]
    exact ⟨e, rfl⟩
  · rw [views, repeated]
    exact ⟨e, rfl⟩

theorem double_trace (h : ReflTransGen (Short R) x y) :
    ReflTransGen (Long R) (x,x) (y,y) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨_, a, b⟩ := double_step e
    exact (ih.tail a).tail b

-- One directed edge flag at each cell. A connected retained six-ring
-- cannot have an edge missing in each half.
theorem no_anonymous_release (missing : Triple S → Prop)
    (safe : ∀ z, ReflTransGen (Long R) (x,x) z → ¬ (missing z.1 ∧ missing z.2))
    (live : ∃ y, ReflTransGen (Short R) x y ∧ missing y) : False := by
  obtain ⟨_, h, cut⟩ := live
  exact safe _ (double_trace h) ⟨cut, cut⟩

-- On a triangle, a clean start makes all cuts equiprobable. An existing
-- two-site trail excludes the link on which it started.
theorem clean_triangle (a b c : ℝ) :
    ((a+b)/2 + (b+c)/2 + (c+a)/2)/3 = (a+b+c)/3 := by ring

theorem one_refusal (lose : ℝ) :
    (1+1)/2 - (lose+1+1)/3 = (1-lose)/3 := by ring

theorem two_histories (lose : ℝ) :
    (1+1)/2 - (lose+1)/2 = (1-lose)/2 := by ring

theorem strict_gain (lose : ℝ) (h : lose < 1) :
    (lose+1+1)/3 < (1:ℝ) := by linarith

-- Two worlds agree on the whole local input. Opening earns extra success
-- probability a in the first and loses b in the second. The rival who
-- can distinguish them takes the better action in each.
theorem equal_regret {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let p := a/(a+b)
    0 < p ∧ p < 1 ∧ (1-p)*a = a*b/(a+b) ∧ p*b = a*b/(a+b) := by
  have hp := add_pos ha hb
  refine ⟨div_pos ha hp, (div_lt_one hp).mpr (by linarith), ?_, ?_⟩
  · field_simp
    ring
  · ring

theorem local_regret {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ) :
    a*b/(a+b) ≤ max ((1-p)*a) (p*b) := by
  have hp := add_pos ha hb
  apply (div_le_iff₀ hp).mpr
  let z := max ((1-p)*a) (p*b)
  have u : (1-p)*a ≤ z := le_max_left _ _
  have v : p*b ≤ z := le_max_right _ _
  change a*b ≤ z*(a+b)
  linarith [mul_le_mul_of_nonneg_right u hb.le, mul_le_mul_of_nonneg_right v ha.le]

theorem mixture {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ) :
    0 < p*a - (1-p)*b ↔ b/(a+b) < p := by
  rw [div_lt_iff₀ (add_pos ha hb)]
  constructor <;> intro h <;> linarith

-- An involution on a fresh input port and a spent output port. Stepping
-- back uses both the new local state and its recorded predecessor.
inductive Port (S : Type*) where
  | fresh : S → Port S
  | spent : S → S → Port S

def exchange (f : S → S) [DecidableEq S] : Port S → Port S
  | .fresh s => .spent (f s) s
  | .spent t s => if t = f s then .fresh s else .spent t s

theorem reverse_exchange (f : S → S) [DecidableEq S] :
    Function.Involutive (exchange f) := by
  intro p
  cases p with
  | fresh s => simp [exchange]
  | spent t s =>
    by_cases e : t = f s
    · subst t
      simp [exchange]
    · simp [exchange, e]

-- Independent replay of the two successful prefixes. A vacancy has
-- code 8. These prefixes have neither previous cuts nor rejected moves.
namespace Replay

structure Slot where
  gap : ℕ
  code : ℕ
  charge : Option (ℕ × ℕ)
  deriving DecidableEq

def vacant (d : ℕ) : Slot := ⟨d, 8, none⟩

def gate (g : ℕ) (right : Bool) : ℕ :=
  (if right then g / 2 else g) % 2

def toll (g : ℕ) := 12 + gate g false + gate g true

def kept (g : ℕ) := if g < 4 then 6 else 14 - toll g

-- Tail of each difference pulse is discarded when the account is full.
def serve (s : Slot) (right : Bool) (q k : ℕ) : Option Slot :=
  let d := s.gap
  let g := s.code
  let e := (d + if right then 1 else 2) % 3
  let y := gate g right == 1
  let cash := kept g + if d == 0 then 32 else 8
  let code := g % 4 + if cash - toll g < 6 then 4 else 0
  if g == 8 then some (vacant e)
  else if y && d == (if right then 1 else 2) then none
  else if cash < toll g then some (vacant e)
  else
    match s.charge with
    | none =>
      let start := if right then (0, q-1) else (q-1, 0)
      some ⟨e, code, if d == 0 then none else some start⟩
    | some (l,r) =>
      let cost := if right then q-k else k
      let credit := (if right then r else l) + if d == 0 then 0 else q
      let a := min (q-1) (credit-cost)
      if credit < cost then (if y then none else some (vacant e))
      else some ⟨e, code, some (if right then (l,a) else (a,r))⟩

-- Mask 0 or 2. A sale at price 12 only occurs from a surviving high.
def buy (old new donor paid : Slot) (right flipRight : Bool) : Slot :=
  let bit := gate donor.code right
  let spread := if flipRight then bit+2*(1-bit) else 3*bit
  if old.code == 8 && donor.code != 8 && donor.gap == 0 && paid.code != 8 &&
      kept donor.code + 32 >= toll donor.code + 6 + 12 then ⟨new.gap, spread, none⟩
  else new

def pair (a b : Slot) (q k r j : ℕ) (flipRight : Bool) : Option (Slot × Slot) := do
  let u ← serve a true q k
  let v ← serve b false r j
  return (buy a u b v false flipRight, buy b v a u true flipRight)

abbrev State := Triple Slot
abbrev Log := List (Slot × Slot)

-- Edges are (0,1), (1,2), (2,0). Record both incident slots before
-- and after each move by site 1. There is no price or site clock in the log.
def run : List ℕ → State → Log → Option (State × Log)
  | [], s, log => some (s, log)
  | i :: tail, (a,b,c), log => do
    if i == 0 then
      let (w,u) ← pair c a 5 2 2 1 false
      run tail (u,b,w) log
    else if i == 1 then
      let (u,v) ← pair a b 2 1 3 1 false
      run tail (u,v,c) ((u,v) :: (a,b) :: log)
    else
      let (v,w) ← pair b c 3 1 5 2 true
      run tail (a,v,w) log

def ready : Slot := ⟨0, 0, none⟩

def history (i j : ℕ) :=
  run [0,0,0,i,j,1,0,2,1,2,1] (ready,ready,ready) []

def result (l r : ℕ) : State :=
  (⟨1,3,some (0,0)⟩, ⟨0,6,some (2,0)⟩, ⟨2,2,some (l,r)⟩)

def receipt : Log :=
  [(⟨1,3,some (0,0)⟩, ⟨0,6,some (2,0)⟩),
   (⟨0,7,some (0,1)⟩, ⟨1,2,none⟩),
   (⟨0,7,some (0,1)⟩, vacant 0),
   (⟨2,3,none⟩, vacant 1),
   (vacant 0, ⟨0,4,some (2,0)⟩),
   (vacant 2, ⟨1,0,none⟩)]

set_option maxRecDepth 8000 in
theorem interchange :
    history 0 2 = some (result 2 0, receipt) ∧
    history 2 0 = some (result 1 1, receipt) := by
  decide +kernel

theorem same_refusal (l r : ℕ) :
    serve (result l r).1 true 2 1 = none ∧
    serve (result l r).2.1 false 3 1 ≠ none := by
  change serve ⟨1, 3, some (0,0)⟩ true 2 1 = none ∧
    serve ⟨0, 6, some (2,0)⟩ false 3 1 ≠ none
  decide +kernel

end Replay

end KitScout
