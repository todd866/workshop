import Unification.CellBio.Origins.ReaderCost

/-! A stationary witness after seven edits. Four downward triggers and
two changes to the top decoder are silent until the first upward trigger. -/
namespace Unification.CellBio.Origins.Triple.Access

def downs : Gate := fun a b c r =>
  if !a && ((b != c) != r) then 1 else 0

def decode : Reader := fun a b c =>
  if !a && (b != c) then true else vote a b c

theorem entries :
    rate up 0 = 3744 ∧ rate downs 0 = 13416 ∧
    rate up 468 = 3276 ∧ rate downs 468 = 15288 ∧
    (sum8 fun a b c => if decode a b c != vote a b c then 1 else 0) = 2 := by
  decide

/-- Every subset of down triggers keeps a bottom-start reader there. -/
def advance (g h : Gate) (i : Nat) (a b c r : Bool) :=
  if g a b c r > 0 then min 2 (i+1)
  else if h a b c r > 0 then i-1 else i

theorem silent (h : Gate) (a b c r : Bool) :
    advance (fun _ _ _ _ => 0) h 0 a b c r = 0 := by
  simp [advance]

abbrev Weights := Nat × Nat × Nat
def z := 1037238630493
def left : Weights := (769604550592,210450416184,57183663717)
def right : Weights := (818339528128,179152076664,39747025701)

def update (x : Nat) (w : Weights) : Weights :=
  let (l,m,t) := w
  let u := rate up x
  let d := rate downs x
  (l*(57122-u)+m*d, l*u+m*(57122-u-d)+t*d, m*u+t*(57122-d))

def balanceAt (w a b : Weights) : Prop :=
  w.1+w.2.1+w.2.2 = z ∧
  50*57122*w.1 = 49*a.1+b.1 ∧
  50*57122*w.2.1 = 49*a.2.1+b.2.1 ∧
  50*57122*w.2.2 = 49*a.2.2+b.2.2

theorem stationary_witness :
    balanceAt left (update 0 left) (update 468 right) ∧
    balanceAt right (update 468 right) (update 0 left) := by
  unfold balanceAt
  decide

def moves (x : Nat) (w : Weights) :=
  (w.1+w.2.1)*rate up x + (w.2.1+w.2.2)*rate downs x

def baseline := credit (mix z z) vote
def atTop := mix left.2.2 right.2.2
def gain := credit atTop decode - credit atTop vote
def scale := 2*z*57122*1000
def cost := moves 0 left + moves 468 right

/-- Even at the highest mean score in this two-type competition the
new reader earns more. B and C share the scale of the move charge. -/
theorem pays : favoured scale baseline gain cost 1 1 := by
  unfold favoured
  decide

theorem all_mixtures (N k : Nat) (hn : 0 < N) (hk : k ≤ N) :
    favoured scale baseline gain cost N k := by
  apply crowding _ _ _ _ _ _ _ hk
  rw [threshold]
  have h := (threshold _ _ _ _ _ _).mp pays
  simp only [Nat.one_mul,Nat.mul_one] at h
  have t := Nat.mul_lt_mul_of_pos_left h hn
  rw [← Nat.left_distrib]
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using t

#print axioms entries
#print axioms silent
#print axioms stationary_witness
#print axioms pays
#print axioms all_mixtures
end Unification.CellBio.Origins.Triple.Access
