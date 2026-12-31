import Std

/-! Condition on decisive comparisons. With seven wins to six,
classify every three-draw law on the 13^3 grid with the independent
two-draw marginals. The opposite world exchanges the two signs. -/
namespace Unification.CellBio.Origins.Triple

abbrev Law := Bool → Bool → Bool → Nat
abbrev Reader := Bool → Bool → Bool → Bool

def pair (a b : Bool) := (if a then 7 else 6) * (if b then 7 else 6) * 13

def pairwise (p : Law) := ∀ a b,
  p false a b + p true a b = pair a b ∧
  p a false b + p a true b = pair a b ∧
  p a b false + p a b true = pair a b

def family (x : Nat) : Law
  | false, false, false => x
  | true, true, true => 559-x
  | true, true, false | true, false, true | false, true, true => 78+x
  | _, _, _ => 468-x

theorem classify (p : Law) :
    pairwise p ↔ ∃ x, x ≤ 468 ∧ p = family x := by
  constructor
  · intro h
    have a := h false false
    have b := h false true
    have c := h true false
    have d := h true true
    simp [pair] at a b c d
    refine ⟨p false false false, by omega, ?_⟩
    funext i j k
    cases i <;> cases j <;> cases k <;> simp [family] <;> omega
  · rintro ⟨x,h,rfl⟩ i j
    cases i <;> cases j <;> simp [family,pair] <;> omega

def sum8 (p : Law) :=
  p false false false + p false false true + p false true false + p true false false +
  p true true false + p true false true + p false true true + p true true true

def credit (p : Law) (f : Reader) := sum8 fun a b c =>
  if f a b c then p a b c else p (!a) (!b) (!c)

def vote : Reader := fun a b c => (a && b) || (a && c) || (b && c)
def odd : Reader := fun a b c => (a != b) != c
def single : Reader := fun a _ _ => a

def optimal (p : Law) (f : Reader) := ∀ a b c,
  (if f a b c then p a b c else p (!a) (!b) (!c)) =
    max (p a b c) (p (!a) (!b) (!c))

theorem dominates (p : Law) (f g : Reader) (h : optimal p f) :
    credit p g ≤ credit p f := by
  have localBound (a b c : Bool) :
      (if g a b c then p a b c else p (!a) (!b) (!c)) ≤
      (if f a b c then p a b c else p (!a) (!b) (!c)) := by
    rw [h]; split <;> omega
  unfold credit sum8
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (localBound _ _ _)
      (localBound _ _ _)) (localBound _ _ _)) (localBound _ _ _))
      (localBound _ _ _)) (localBound _ _ _)) (localBound _ _ _)) (localBound _ _ _)

theorem regions (x : Nat) (hx : x ≤ 468) :
    (optimal (family x) odd ↔ x ≤ 195) ∧
    (optimal (family x) vote ↔ 195 ≤ x ∧ x ≤ 279) ∧
    (optimal (family x) (fun a b c => !odd a b c) ↔ 280 ≤ x) := by
  simp [optimal, Bool.forall_bool, family, odd, vote]
  omega

theorem guaranteed (p : Law) (h : pairwise p) :
    sum8 p = 2197 ∧ credit p single = 2366 := by
  obtain ⟨x,hx,rfl⟩ := (classify p).mp h
  simp [sum8, credit, single, family]
  omega

theorem robust (f : Reader) :
    pairwise (family 195) ∧ credit (family 195) f ≤ 2366 := by
  have h := (classify _).mpr ⟨195, by decide, rfl⟩
  have opt := ((regions 195 (by decide)).2.1).mpr (by decide)
  exact ⟨h, Nat.le_trans (dominates _ _ f opt) (by decide)⟩

theorem examples :
    credit (family 0) vote = 1586 ∧ credit (family 0) odd = 3926 ∧
    credit (family 216) vote = 2450 ∧
    credit (family 468) (fun a b c => !odd a b c) = 4212 := by decide

/-- With the labels freshly swapped by a fair draw, even the full
unlabelled triple has a distribution independent of x. -/
def hidden (p : Law) : Law := fun a b c => p a b c + p (!a) (!b) (!c)

theorem erased (p : Law) (h : pairwise p) :
    hidden p = hidden (family 216) := by
  obtain ⟨x,hx,rfl⟩ := (classify p).mp h
  funext a b c
  cases a <;> cases b <;> cases c <;> simp [hidden, family] <;> omega

/-- Keep the same hidden assignment for one more independent
decisive comparison with weights 7 and 6. A simultaneous exchange
of all four labels preserves parity agreement. -/
def agree (p : Law) := sum8 fun a b c =>
  p a b c * (if odd a b c then 7 else 6)

def swap (p : Law) : Law := fun a b c => p (!a) (!b) (!c)

theorem reference (x : Nat) (hx : x ≤ 468) :
    agree (family x) + 4*x = 15145 ∧
    (sum8 fun a b c => swap (family x) a b c * (if odd a b c then 6 else 7)) =
      agree (family x) := by
  simp [agree, sum8, swap, odd, family]
  omega

theorem identifies (p q : Law) (hp : pairwise p) (hq : pairwise q)
    (eq : agree p = agree q) : p = q := by
  obtain ⟨x,hx,rfl⟩ := (classify p).mp hp
  obtain ⟨y,hy,rfl⟩ := (classify q).mp hq
  have a := (reference x hx).1
  have b := (reference y hy).1
  rw [show x = y by omega]

/-- Guess the label that is more often the next sign after the word.
The fourth sign agrees with the hidden label in seven of thirteen cases,
independently of the word given the label. The prior is uniform. -/
def predict (p : Law) : Reader := fun a b c =>
  let s := p a b c
  let t := swap p a b c
  decide (6*s + 7*t ≤ 7*s + 6*t)

/-- The population rule learned from a noisy fourth sign is optimal
for the hidden assignment for any law with label exchange symmetry. -/
theorem predicts_label (p : Law) : optimal p (predict p) := by
  intro a b c
  simp [predict, swap]
  grind

theorem independent :
    ∀ a b c, family 216 a b c =
      (if a then 7 else 6)*(if b then 7 else 6)*(if c then 7 else 6) := by
  decide

#print axioms predicts_label
#print axioms independent
#print axioms erased
#print axioms reference
#print axioms identifies
#print axioms classify
#print axioms dominates
#print axioms regions
#print axioms guaranteed
#print axioms robust
#print axioms examples
end Unification.CellBio.Origins.Triple
