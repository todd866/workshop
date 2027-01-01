import Unification.Signalling.EchoReceipt

/-! When does a transfer record add value beyond the current balance? -/
namespace Unification.Signalling.TransferCue

-- Integer totals use a common denominator for probabilities and payoffs.
def takeIf (openGate : Bool) (x : Int) := if openGate then x else 0

def extra (a b : Int) := max a 0 + max b 0 - max (a+b) 0

theorem split (a b : Int) :
    extra a b = min (max a 0) (max (-b) 0) + min (max b 0) (max (-a) 0) := by
  unfold extra
  omega

theorem useful (a b : Int) :
    0 < extra a b ↔ (a > 0 ∧ b < 0) ∨ (b > 0 ∧ a < 0) := by
  unfold extra
  omega

-- A list has one entry per distinct current balance. The two entries
-- within a pair come from histories ending in a gain or loss.
abbrev Bin := Int × Int

def total (f : Bin → Int) : List Bin → Int
  | [] => 0
  | x :: xs => f x + total f xs

def best (x : Bin) := max (x.1 + x.2) 0
def readBoth (x : Bin) := max x.1 0 + max x.2 0

theorem optimal {α : Type} (xs : List Bin) (pay : Bin → α → Int)
    (rule : Bin → α) (value : Bin → Int)
    (bound : ∀ x a, pay x a ≤ value x) (hit : ∀ x, pay x (rule x) = value x) :
    (∀ f : Bin → α, total (fun x => pay x (f x)) xs ≤ total value xs) ∧
    total (fun x => pay x (rule x)) xs = total value xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    constructor
    · intro f
      simp only [total]
      have := ih.1 f
      have := bound x (f x)
      omega
    · simp only [total, hit]

theorem stock (xs : List Bin) :
    (∀ f : Bin → Bool, total (fun x => takeIf (f x) (x.1+x.2)) xs ≤ total best xs) ∧
    total (fun x => takeIf (decide (0 < x.1+x.2)) (x.1+x.2)) xs = total best xs :=
  optimal xs (fun x a => takeIf a (x.1+x.2)) (fun x => decide (0 < x.1+x.2))
    best (by intro x a; cases a <;> simp [takeIf, best] <;> omega)
    (by intro x; simp [takeIf, best]; split <;> omega)

theorem marked (xs : List Bin) :
    (∀ f : Bin → Bool × Bool,
      total (fun x => takeIf (f x).1 x.1 + takeIf (f x).2 x.2) xs ≤ total readBoth xs) ∧
    total (fun x => takeIf (decide (0 < x.1)) x.1 + takeIf (decide (0 < x.2)) x.2) xs =
      total readBoth xs :=
  optimal xs (fun x (a : Bool × Bool) => takeIf a.1 x.1 + takeIf a.2 x.2)
    (fun x => (decide (0 < x.1), decide (0 < x.2))) readBoth
    (by intro x a; unfold takeIf readBoth; split <;> split <;> omega)
    (by intro x; simp [takeIf, readBoth]; split <;> split <;> omega)

theorem premium (xs : List Bin) :
    total readBoth xs - total best xs = total (fun x => extra x.1 x.2) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total]
    change readBoth x + _ - (best x + _) = (readBoth x - best x) + _
    omega

-- m+1 equally likely starting balances spaced two units apart.
def balances (a b : Int) (m : Nat) : List Bin :=
  (0,b) :: (a,0) :: List.replicate m (a,b)

theorem overlap (a b : Int) (m : Nat) :
    total readBoth (balances a b m) - total best (balances a b m) =
      (m : Int) * extra a b := by
  rw [premium]
  have h : ∀ n : Nat, total (fun x => extra x.1 x.2) (List.replicate n (a,b)) =
      (n : Int) * extra a b := by
    intro n
    induction n with
    | zero => simp [total]
    | succ n ih => simp [List.replicate_succ, total, ih, Int.add_mul, Int.add_comm]
  simp only [balances, total, h]
  have l : extra 0 b = 0 := by unfold extra; omega
  have r : extra a 0 = 0 := by unfold extra; omega
  rw [l, r]; omega

theorem fair (k n : Int) :
    extra (k-(n-k)) ((n-k)-k) = max (2*k-n) (n-2*k) := by
  unfold extra
  omega

end Unification.Signalling.TransferCue
