import KitLoad
import KitRouting

/-! One packet per port, on a live link. See KIT_FREIGHT.md.
    false is the end charged one unit, true the end charged two.
    A word lists attempts on this end's own moves, one per pair. -/
namespace KitFreight
abbrev Bank := Fin 3

def charge (r : Bool) : ℕ := if r then 2 else 1
def first (r : Bool) (x : Bank) := decide (charge r ≤ x.val)
def step (r : Bool) (x : Bank) : Bank :=
  ⟨KitLoad.next 3 (charge r) x.val, KitLoad.bounded _ _ _ (by cases r <;> decide) x.isLt⟩

-- The same funded link, read at the opposite endpoint.
theorem mirror : ∀ (x y : Bank), x.val + y.val = 2 →
    first false x = !first true y ∧
    (step false x).val + (step true y).val = 2 := by decide

-- At a tie, the sender either moves first or moves after the consumer.
-- The consumer takes all available stock. A redundant load buys nothing.
def draw (lead full a : Bool) : ℤ := if full || (lead && a) then 3 else 0
def stock (lead a : Bool) := !lead && a
def cost (c : ℤ) (a : Bool) := if a then c else 0

def gain (c : ℤ) (r : Bool) (x : Bank) (full : Bool) : List Bool → ℤ
  | [] => 0
  | a::w => draw (first r x) full a - cost c a +
            gain c r (step r x) (stock (first r x) a) w

def total (c : ℤ) (r : Bool) (w : List Bool) : ℤ :=
  gain c r 0 false w + gain c r 1 false w + gain c r 2 false w

-- A preloaded packet matters only on the next pair.
theorem fill (c : ℤ) (r : Bool) (x : Bank) (a : Bool) (w : List Bool) :
    gain c r x true (a::w) =
    gain c r x false (a::w) + (if first r x && a then 0 else 3) := by
  simp only [gain,draw]
  cases first r x <;> cases a <;> simp <;> omega

def available (r : Bool) (x : Bank) (b : Bool) :=
  first r x || !(first r (step r x) && b)

theorem front (c : ℤ) (r : Bool) (x : Bank) (a b : Bool) (w : List Bool) :
    gain c r x false (a::b::w) = gain c r (step r x) false (b::w) +
      (if a then (if available r x b then 3 else 0) - c else 0) := by
  rw [gain]
  unfold available draw cost stock
  cases first r x <;> cases a <;> simp [fill] <;> (first | omega | (split_ifs <;> simp_all <;> omega))

theorem leading (c : ℤ) (r a b : Bool) (w : List Bool) :
    total c r (a::b::w) = total c r (b::w) +
      (if a then 9-3*c-(if b then 3 else 0) else 0) := by
  unfold total
  rw [front, front c r 1 a b, front c r 2 a b]
  cases r <;> cases a <;> cases b <;> norm_num [available, first, step, KitLoad.next, charge] <;> omega

theorem finalMove (c : ℤ) (r a : Bool) :
    total c r [a] = (if a then (if r then 3 else 6) - 3*c else 0) := by
  cases r <;> cases a <;> simp [total, gain, first, charge, draw, cost] <;> omega

-- c=1 gives surplus over retaining everything. With half assortment,
-- c=2 gives twice the fitness increment after cancelling common terms.
theorem blind (r : Bool) (w : List Bool) :
    total 1 r w ≤ 3 * (w.length : ℤ) ∧
    total 2 r w ≤ 3 * ((w.length / 2 : ℕ) : ℤ) := by
  induction w using List.twoStepInduction with
  | nil => simp [total,gain]
  | singleton a => rw [finalMove, finalMove]; cases a <;> cases r <;> decide
  | cons_cons a b w ih ih' =>
    rw [leading,leading]
    cases b
    · have skip (c : ℤ) : total c r (false::w) = total c r w := by
        cases w with
        | nil => simp [total, gain, draw,cost]
        | cons => simp [leading]
      rw [skip, skip]
      cases a <;> simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte] <;> omega
    · specialize ih' true
      cases a <;> simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte] at * <;> omega

-- Only send if the other party will act before we do again.
-- clip=true suppresses a stranded load on the last move.
def send (clip r : Bool) (x : Bank) (n : ℕ) :=
  first r x || ((!clip || decide (0 < n)) && !first r (step r x))

def plan (clip r : Bool) (x : Bank) : ℕ → List Bool
  | 0 => []
  | n+1 => send clip r x n :: plan clip r (step r x) n

theorem localRule : ∀ (r : Bool) (x : Bank),
    send false r x 0 = decide (x.val ≠ charge r - 1) := by decide

def value (c : ℤ) (clip r : Bool) (x : Bank) (n : ℕ) :=
  gain c r x false (plan clip r x n)

def sumValue (c : ℤ) (clip r : Bool) (n : ℕ) :=
  value c clip r 0 n + value c clip r 1 n + value c clip r 2 n


theorem advance (c : ℤ) (clip r : Bool) (x : Bank) (n : ℕ) :
    value c clip r x (n+2) = value c clip r (step r x) (n+1) +
      (if send false r x 0 then 3-c else 0) := by
  unfold value
  rw [plan,plan,front]
  congr 1
  by_cases h : first r x = true
  · simp [available,send,h]
  · cases j : first r (step r x) <;> simp [available,send,h,j]

theorem totals (c : ℤ) (clip r : Bool) (n : ℕ) :
    sumValue c clip r (n+1) =
      (2*((n:ℤ)+1))*(3-c) - (if r then (if clip then 3-c else 3) else 0) := by
  induction n with
  | zero =>
    cases clip <;> cases r <;>
      norm_num [sumValue,value,plan,gain,draw,cost,send,first,charge,step,KitLoad.next] <;> ring
  | succ n ih =>
    unfold sumValue at *
    rw [advance,advance,advance]
    simp only [Nat.cast_succ]
    cases r <;> simp only [localRule] <;>
      norm_num [charge, step, KitLoad.next] at * <;> linarith

-- No second scheduler, even with foresight, can beat the policy with
-- a sensor for the last remaining packet. Stock may save one purchase.
def bonus (c : ℤ) (r : Bool) (x : Bank) (full : Bool) (n : ℕ) : ℤ :=
  if full && decide (n > 0) then (if first r x then c else 3) else 0

theorem optimum (c : ℤ) (hc : 0 ≤ c) (ht : c ≤ 3) (r : Bool)
    (x : Bank) (full : Bool) (w : List Bool) :
    gain c r x full w ≤ value c true r x w.length + bonus c r x full w.length := by
  induction w generalizing x full with
  | nil => simp [value, plan, gain, bonus]
  | cons a w ih =>
    have h := ih (step r x) (stock (first r x) a)
    rw [gain, List.length_cons]
    apply le_trans (add_le_add (le_refl _) h)
    cases hw : w.length with
    | zero =>
      simp only [value,plan,gain,bonus,draw,cost,send]
      cases first r x <;> cases a <;> cases full <;> simp <;> omega
    | succ n =>
      rw [advance]
      unfold bonus stock send draw cost
      cases first r x <;> cases first r (step r x) <;>
        cases a <;> cases full <;> simp <;> omega

-- No final sensor for the focal policy. The same moving rule is
-- compared with *any* two private strings, including unequal ones.
def six (c : ℤ) (n : ℕ) :=
  sumValue c false false n + sumValue c false true n

theorem six_exact (n : ℕ) (hn : 0 < n) :
    six 1 n = 8*(n:ℤ)-3 ∧ six 2 n = 4*(n:ℤ)-3 := by
  cases n with
  | zero => omega
  | succ n => unfold six; simp only [totals]; norm_num; omega

theorem both_gaps (a b : List Bool) (n : ℕ) (hn : 4 ≤ n)
    (ha : a.length = n) (hb : b.length = n) :
    total 1 false a + total 1 true b + (2*(n:ℤ)-3) ≤ six 1 n ∧
    total 2 false a + total 2 true b + ((n:ℤ)-3) ≤ six 2 n := by
  have A := blind false a
  have B := blind true b
  obtain ⟨i,j⟩ := six_exact n (by omega)
  rw [ha] at A
  rw [hb] at B
  omega

-- Test the two complementary directions, not just the first mover.
-- On a single trajectory, two consecutive first/second observations
-- identify the next bank with no global timestamp.
theorem two_samples : ∀ (r : Bool) (x y : Bank), first r x = first r y →
    first r (step r x) = first r (step r y) → x = y := by decide

-- Given expected outgoing attempts a and deliveries d, a fraction t
-- of partners share this type and the rest give mean deliveries m.
def tickets (n t m a d : ℝ) := n - a + 3*(t*d+(1-t)*m)

theorem split (n t m a d b e : ℝ) :
    tickets n t m a d - tickets n t m b e =
      3*t*(d-e) - (a-b) := by unfold tickets; ring

theorem private_cost (n a d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    n-a < n+3*d := by linarith

theorem beats_blind (n m a d : ℝ) (blindScore : 3*d-2*a ≤ n/2) :
    tickets n (1/2) m a d + (n-3)/12 ≤
      tickets n (1/2) m (2*n/3) ((4*n-1)/6) := by
  unfold tickets
  linarith

theorem cost_threshold (n m a d t : ℝ) (h : 0 < d) :
    tickets n t m 0 0 < tickets n t m a d ↔ a/(3*d) < t := by
  rw [div_lt_iff₀ (by linarith : 0 < 3*d)]
  unfold tickets
  constructor <;> intro h' <;> linarith

theorem share_grows (p w v : ℝ) (hp : 0 < p) (ht : p < 1)
    (hv : 0 ≤ v) (hw : v < w) :
    p < p*w/(p*w+(1-p)*v) := by
  have ht' : 0 < 1-p := by linarith
  rw [lt_div_iff₀ (add_pos_of_pos_of_nonneg (mul_pos hp (by linarith : 0 < w))
    (mul_nonneg ht'.le hv))]
  nlinarith only [mul_pos (mul_pos hp ht') (sub_pos.mpr hw)]

-- The two ends advance their own phase by one per pair. Waiting for
-- label zero takes 0, 2, 1 pairs from labels 0, 1, 2 respectively.
def atLabel (r : Bool) (x p : Bank) : Bank :=
  if p = 0 then x else if p = 1 then step r (step r x) else step r x

theorem uniformLabel : ∀ (r : Bool) (x p p' : Bank),
    atLabel r x p = atLabel r x p' ↔ p = p' := by decide

-- All six switches are independently programmable. No last-move sensor.
def actions (r : Bool) (x : Bank) (m : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => m.testBit x.val :: actions r (step r x) m n

def arm (r : Bool) (m : ℕ) :=
  gain 2 r 0 false (actions r 0 m 30) + gain 2 r 1 false (actions r 1 m 30) +
  gain 2 r 2 false (actions r 2 m 30)

set_option maxHeartbeats 1200000 in
theorem arms :
    (∀ m : Fin 8, arm false m.val ≤ if m.val = 6 then 60 else 57) ∧
    (∀ m : Fin 8, arm true m.val ≤ if m.val = 5 then 57 else 54) ∧
    arm false 6 = 60 ∧ arm true 5 = 57 ∧
    arm false 0 = 0 ∧ arm true 0 = 0 ∧ arm false 2 = 30 ∧ arm true 1 = 27 := by
  decide +kernel

theorem margin (a b : Fin 8) (outside : a.val ≠ 6 ∨ b.val ≠ 5) :
    arm false a.val + arm true b.val ≤ 114 := by
  have h := arms.1 a
  have j := arms.2.1 b
  split_ifs at h j <;> omega

-- If each beneficial single switch can pass through reproduction, the
-- winner has support. The indices encode left mask + 8 * right mask.
theorem reach (mass : ℕ → ℕ → ℝ) (seed : 0 < mass 0 0)
    (flip : ∀ i a b : ℕ, a ^^^ b ∈ [1,2,4,8,16,32] →
      0 < mass i a → 0 < mass (i+1) b) : 0 < mass 4 46 :=
  flip 3 14 46 (by decide) (flip 2 6 14 (by decide)
    (flip 1 2 6 (by decide) (flip 0 0 2 (by decide) seed)))

noncomputable def win (m : ℝ) := tickets 30 (1/2) m 20 (119/6)
def Round (μ x y : ℝ) : Prop :=
  ∃ m R : ℝ, 0 ≤ m ∧ m ≤ 30 ∧ R ≤ 30 + 114/12 + 3*m/2 ∧
    (1-6*μ)*x*win m ≤ y*(x*win m + (1-x)*R)

theorem selection (μ : ℝ) (hu : μ ≤ 1/200000)
    (x : ℕ → ℝ) (seed : 0 < x 4) (unit : ∀ t, 0 ≤ x t ∧ x t ≤ 1)
    (round : ∀ t, Round μ (x t) (x (t+1))) :
    ∃ N : ℕ, ∀ t ≥ N, 49/50 ≤ x t := by
  apply KitRouting.eventual (e := 1/1000000) seed (by norm_num) (by norm_num)
  intro t _
  obtain ⟨m,R,lo,hi,h,keep⟩ := round t
  have hw : 0 < win m := by unfold win tickets; linarith
  have gap : 600*R ≤ 599*win m := by unfold win tickets; linarith
  exact KitRouting.policyStep (unit t).1 (unit t).2 (unit (t+1)).1 hw hu gap rfl keep

-- Reversible carrier. Coordinates are the shared slot, the private
-- supply and the receiving port. Payloads can include an arbitrary label.
abbrev Ports (α : Type) := α × α × α

def loadPort {α : Type} (a : Bool) (z : Ports α) : Ports α :=
  if a then (z.2.1, z.1, z.2.2) else z

def unloadPort {α : Type} (z : Ports α) : Ports α := (z.2.2,z.2.1,z.1)

def operate {α : Type} (lead a : Bool) (z : Ports α) : Ports α :=
  if lead then unloadPort (loadPort a z) else loadPort a (unloadPort z)

theorem reverse_ports {α : Type} (lead a : Bool) (z : Ports α) :
    operate (!lead) a (operate lead a z) = z := by
  cases lead <;> cases a <;> rfl

theorem packet_law : ∀ lead full a : Bool,
    (operate lead a (full,true,false)).1 = stock lead a ∧
    (if (operate lead a (full,true,false)).2.2 then (3:ℤ) else 0) =
      draw lead full a := by decide

-- This also recovers the switch setting from the resulting account
-- for fixed masks. No list of past decisions has to be appended.
def tick {α : Type} (r : Bool) (rule : Bank → Bool) (z : Bank × Ports α) :=
  (step r z.1, operate (first r z.1) (rule z.1) z.2)

theorem invert_tick {α : Type} (r : Bool) (rule : Bank → Bool) (z : Bank × Ports α) :
    let out := tick r rule z
    let old := step (!r) out.1
    (old, operate (!(first r old)) (rule old) out.2) = z := by
  have inv : ∀ (s : Bool) (x : Bank), step (!s) (step s x) = x := by decide
  rcases z with ⟨x,p⟩
  simp only [tick,inv,reverse_ports]

end KitFreight
