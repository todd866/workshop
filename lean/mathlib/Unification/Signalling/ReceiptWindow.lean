import Unification.Signalling.RepairToken

/-! A reserved window carries copies of one quota. A receipt can
suppress later transmissions. At close the latch fires at most once. -/
namespace Unification.Signalling.ReceiptWindow

/-- Potential forward delivery and successful return receipt. -/
def fired : Bool → List (Bool × Bool) → Bool
  | b, [] => b
  | b, (d,a)::xs => if d && a then true else fired (b || d) xs

theorem outcome (xs : List (Bool × Bool)) (b : Bool) :
    fired b xs = (b || xs.any Prod.fst) := by
  induction xs generalizing b with
  | nil => simp [fired]
  | cons x xs ih =>
    obtain ⟨d,a⟩ := x
    cases b <;> cases d <;> cases a <;> simp [fired,ih]

/-- p and q are independent forward and receipt loss probabilities.
Receipt price a is in units of forward transmission cost. Tail cost is v. -/
def bill (p q a v : Rat) (ack : Bool) :=
  if ack then 1 + p*v + (1-p)*(a+q*v) else 1+v

def policy (p q a : Rat) : List Bool → Rat
  | [] => 0
  | b::bs => bill p q a (policy p q a bs) b

def best (p q a : Rat) : Nat → List Bool
  | 0 => []
  | n+1 =>
    let bs := best p q a n
    decide (a < (1-q)*policy p q a bs) :: bs

theorem size (p q a : Rat) (n : Nat) : (best p q a n).length = n := by
  induction n <;> simp_all [best]

theorem saving (p q a v : Rat) :
    bill p q a v false - bill p q a v true = (1-p)*((1-q)*v-a) := by
  simp [bill]
  grind

theorem optimal (p q a : Rat) (hp : 0 ≤ p) (up : p ≤ 1) (hq : 0 ≤ q)
    (bs : List Bool) : policy p q a (best p q a bs.length) ≤ policy p q a bs := by
  induction bs with
  | nil => exact Rat.le_refl
  | cons b bs ih =>
    let v := policy p q a (best p q a bs.length)
    have hn : 0 ≤ 1-p := by grind
    have mono : bill p q a v b ≤ bill p q a (policy p q a bs) b := by
      have h := Rat.mul_le_mul_of_nonneg_left ih hp
      have t := Rat.mul_le_mul_of_nonneg_left
        (Rat.mul_le_mul_of_nonneg_left ih hq) hn
      cases b <;> simp only [bill,v] <;> grind
    simp only [List.length_cons,best,policy]
    apply Rat.le_trans _ mono
    change bill p q a v (decide (a < (1-q)*v)) ≤ bill p q a v b
    have eq := saving p q a v
    by_cases h : a < (1-q)*v
    · have := Rat.mul_nonneg hn (show 0 ≤ (1-q)*v-a by grind)
      cases b <;> simp [h] <;> grind
    · have := Rat.mul_nonneg hn (show 0 ≤ a-(1-q)*v by grind)
      cases b <;> simp [h] <;> grind

#print axioms outcome
#print axioms optimal
end Unification.Signalling.ReceiptWindow
