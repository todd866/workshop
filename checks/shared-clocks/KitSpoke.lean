import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Reversible local readers for KIT_SPOKE.md.
The ideal crossing law and its recurrence analysis are external to this file. -/
namespace KitSpoke

/-- Empty states in an optimal recurrent component are closed under FF and FB.
An FF successor must also cash B and stay in that component. If FF forgets
nothing, every empty state there is such a successor. -/
theorem trapped {E X : Type} [Finite E] (label : E → X) (ff : E → E)
    (fb cashB : X → X) (holdF holdB : X → Bool)
    (fav : ∀ i, holdF (label i) = true)
    (can : ∀ i, ∃ j, fb (label i) = label j)
    (reverse : ∀ i, holdB (label (ff i)) = false ∧ ∃ j, cashB (label (ff i)) = label j)
    (h : Function.Injective ff) :
    ∀ i, holdF (label i) = true ∧ holdB (label i) = false ∧
      (∃ j, fb (label i) = label j) ∧ (∃ j, cashB (label i) = label j) := by
  intro i
  obtain ⟨u, rfl⟩ := Finite.surjective_of_injective h i
  exact ⟨fav _, (reverse u).1, can _, (reverse u).2⟩

inductive State (J : Type) where
  | free
  | ready (sign : Bool) (stage : J)
  | held (sign : Bool) (source : Option J)

inductive Act where
  | store | single | cancel | double

open State Act
variable {J : Type} [DecidableEq J] (r : Equiv.Perm J) (z : J)

def step (s : Bool) : State J → State J × Act
  | free => (held s none, store)
  | ready g j =>
      if s = g then (held g (some j), store)
      else (if r j = z then free else ready g (r j), single)
  | held g i =>
      if s = g then (ready g (r (i.getD z)), double)
      else (match i with | none => free | some j => ready g j, cancel)

def pos (z : J) : State J → J
  | free => z
  | ready _ j => j
  | held _ i => i.getD z

def neutral : State J → Bool
  | free | held _ none => true
  | _ => false

def advance (old : Bool) : Act → Bool
  | single => true
  | double => false
  | _ => old

def charged (z : J) (s : Bool) : State J → Bool
  | held g i => decide (s = g ∧ i.getD z = z)
  | _ => false

def undo (s flag : Bool) : State J × Act → State J
  | (held _ none, store) => free
  | (held g (some j), store) => ready g j
  | (free, single) => ready (!s) (r.symm z)
  | (ready _ k, single) => ready (!s) (r.symm k)
  | (free, cancel) => held (!s) none
  | (ready _ k, cancel) => held (!s) (some k)
  | (ready g k, double) =>
      held g (if r.symm k = z ∧ flag = true then none else some (r.symm k))
  | _ => free

theorem phase (s : Bool) (q : State J) :
    pos z (step r z s q).1 =
    match (step r z s q).2 with
    | single | double => r (pos z q)
    | _ => pos z q := by
  cases q with
  | free => rfl
  | ready g j =>
    by_cases a : s = g
    · simp [step, a, pos]
    · by_cases b : r j = z <;> simp [step, a, b, pos]
  | held g i => cases i <;> by_cases a : s = g <;> simp [step, a, pos]

theorem invert (s flag : Bool) (q : State J)
    (h : charged z s q = true → flag = neutral q) :
    undo r z s flag (step r z s q) = q := by
  cases q with
  | free => rfl
  | ready g j =>
    by_cases a : s = g
    · simp [step, a, undo]
    · have e : (!s) = g := by cases s <;> cases g <;> simp_all
      by_cases b : r j = z
      · have t : r.symm z = j := by rw [← b, r.symm_apply_apply]
        simp [step, a, b, undo, e, t]
      · simp [step, a, b, undo, e]
  | held g i =>
    by_cases a : s = g
    · subst s
      cases i with
      | none => simp [charged, neutral] at h; simp [step, undo, h]
      | some j =>
        by_cases b : j = z
        · subst j
          simp [charged, neutral] at h
          simp [step, undo, h]
        · simp [step, undo, b]
    · have e : (!s) = g := by cases s <;> cases g <;> simp_all
      cases i <;> simp [step, a, undo, e]

theorem collision (s : Bool) :
    (held s none : State J) ≠ held s (some z) ∧
    step r z s (held s none) = step r z s (held s (some z)) := by
  simp [step]

def consistent (z : J) (q : State J) (last : Bool) : Prop :=
  neutral q = (last && decide (pos z q = z))

theorem preserve (s last : Bool) (q : State J) (h : consistent z q last) :
    consistent z (step r z s q).1 (advance last (step r z s q).2) := by
  cases q with
  | free => simpa [consistent, step, pos, neutral, advance] using h
  | ready g j =>
    by_cases a : s = g
    · simp only [step, ite_eq_left a]
      exact h
    · by_cases b : r j = z <;> simp [consistent, step, pos, neutral, advance, a, b]
  | held g i =>
    by_cases a : s = g
    · simp [consistent, step, neutral, advance, a]
    · simp only [step, ite_eq_right a]
      cases i <;> exact h

theorem reuse (s last : Bool) (q : State J) (h : consistent z q last) :
    undo r z s last (step r z s q) = q := by
  apply invert
  intro hc
  have h0 : pos z q = z := by
    cases q <;> simp [charged, pos] at hc ⊢
    exact hc.2
  simpa [consistent, h0] using h.symm


-- A complete local trace can be run backwards with the original signs,
-- actions and the kind of the most recent previous release.
def run (q : State J) : List Bool → State J
  | [] => q
  | s :: ss => run (step r z s q).1 ss

def record (q : State J) (last : Bool) : List Bool → List (Bool × Bool × Act)
  | [] => []
  | s :: ss =>
    let res := step r z s q
    (s, last, res.2) :: record res.1 (advance last res.2) ss

def rewind (q : State J) (events : List (Bool × Bool × Act)) : State J :=
  events.foldr (fun e x => undo r z e.1 e.2.1 (x, e.2.2)) q

theorem backwards (ss : List Bool) (q : State J) (last : Bool) (h : consistent z q last) :
    rewind r z (run r z q ss) (record r z q last ss) = q := by
  induction ss generalizing q last with
  | nil => rfl
  | cons s ss ih =>
    simp only [run, record, rewind, List.foldr_cons]
    have ht := ih _ _ (preserve r z s last q h)
    unfold rewind at ht
    rw [ht]
    exact reuse r z s last q h

def stamps (last : Bool) : List (Bool × Act) → List (Bool × Bool × Act)
  | [] => []
  | (s, a) :: ss => (s, last, a) :: stamps (advance last a) ss

def trace (q : State J) : List Bool → List (Bool × Act)
  | [] => []
  | s :: ss =>
    let res := step r z s q
    (s, res.2) :: trace res.1 ss

theorem labels_from_actions (ss : List Bool) (q : State J) (last : Bool) :
    stamps last (trace r z q ss) = record r z q last ss := by
  induction ss generalizing q last with
  | nil => rfl
  | cons s ss ih => simp only [record, stamps, trace, ih]

theorem reuse_trace (ss : List Bool) (q : State J) (last : Bool) (h : consistent z q last) :
    rewind r z (run r z q ss) (stamps last (trace r z q ss)) = q := by
  rw [labels_from_actions]
  exact backwards r z ss q last h

def full : State J → Bool
  | held _ _ => true
  | _ => false

def paid : Act → Bool
  | single | double => true
  | _ => false

def unpack : Bool → Bool → Act
  | false, false => store
  | false, true => single
  | true, false => cancel
  | true, true => double

theorem binary_step (s : Bool) (q : State J) :
    unpack (full q) (paid (step r z s q).2) = (step r z s q).2 ∧
    (!full q && !paid (step r z s q).2) = full (step r z s q).1 := by
  cases q with
  | free => exact ⟨rfl, rfl⟩
  | ready g j =>
    by_cases a : s = g <;> by_cases b : r j = z <;> simp [a, b, step, full, paid, unpack]
  | held g i =>
    cases i <;> by_cases a : s = g <;> simp [a, step, full, paid, unpack]

def readBits (busy : Bool) : List (Bool × Bool) → List (Bool × Act)
  | [] => []
  | (s, bit) :: ss => (s, unpack busy bit) :: readBits (!busy && !bit) ss

def bits (q : State J) (ss : List Bool) :=
  (trace r z q ss).map (fun e => (e.1, paid e.2))

theorem parse_bits (ss : List Bool) (q : State J) :
    readBits (full q) (bits r z q ss) = trace r z q ss := by
  unfold bits
  induction ss generalizing q with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨ha,hb⟩ := binary_step r z s q
    simp only [trace, List.map_cons, readBits, ha, hb, ih]

theorem binary_rewind (ss : List Bool) (q : State J) (last : Bool)
    (h : consistent z q last) :
    rewind r z (run r z q ss)
      (stamps last (readBits (full q) (bits r z q ss))) = q := by
  rw [parse_bits]
  exact reuse_trace r z ss q last h

def word : List Bool := [false, true, true, false, false, true]

def actions (g : Bool) : List Act :=
  (trace (Equiv.refl Unit) () (ready g ()) word).map Prod.snd

theorem same_receipts :
    let q := fun g => run (Equiv.refl Unit) () (ready g ()) word
    q false = free ∧ q true = free ∧
    (actions false).filter paid = [single, double, single] ∧
    (actions true).filter paid = [single, double, single] ∧
    (actions false).map paid = [false, false, true, false, true, true] ∧
    (actions true).map paid = [true, false, true, true, false, false] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem waiting (e f g : ℝ) (hs : e = 1/2 + (2+e)/2)
    (hf : f = 2 + f/2 + g/4) (hg : g = 2 + g/2) :
    e = 3 ∧ f = 6 ∧ g = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem release_balance (d s : ℝ) (h : s = d/2) :
    d = (2/3)*(s+d) := by linarith

theorem trade (l : ℝ) (hl : 0 < l) :
    ((3*l+6)-6) * (2/(3*l)) = 2 := by
  field_simp
  ring

noncomputable def cost (a c l : ℝ) := a*(4*l+3)+c/l

theorem marginal (a c l : ℝ) (hl : 0 < l) :
    (cost a c (l+1) - cost a c l) * (l*(l+1)) = 4*a*l*(l+1)-c := by
  have hx : 0 < l+1 := by linarith
  unfold cost
  field_simp
  ring

theorem square_gap (l : ℝ) (hl : 0 < l) :
    (cost (1/64) 1 l - 35/64) * (16*l) = (l-4)^2 := by
  unfold cost
  field_simp
  ring

theorem beats_static (a d c f : ℝ) (hf : 0 < f) :
    (a/3 + 2*(d-c)/(3*f) > 3*a ∧ a/3 + 2*(d-c)/(3*f) > d/(2*f)) ↔
    (c < d-4*a*f ∧ c < d/4+a*f/2) := by
  constructor
  · rintro ⟨u,v⟩
    field_simp at u v
    constructor <;> linarith
  · rintro ⟨u,v⟩
    constructor <;> field_simp <;> linarith

end KitSpoke
