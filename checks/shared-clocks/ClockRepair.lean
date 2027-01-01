import Mathlib

namespace ClockRepair

-- If both stores were empty at the first visit, only its store can
-- reject the second visit. keep means the first store did not drain.
def rejected (x y keep : Bool) := (x == y) && keep

theorem sound (x keep : Bool) : rejected x (!x) keep = false := by
  cases x <;> rfl

theorem fault (x : Bool) : rejected x x true = true := by cases x <;> rfl

-- Retain the displaced producer choice on a blank tape cell.
def install (b : Bool) (pair : Bool × Bool) := (xor pair.2 b, pair.1)
def restore (b : Bool) (pair : Bool × Bool) := (pair.2, xor pair.1 b)
theorem reversible (b : Bool) (p : Bool × Bool) : restore b (install b p) = p := by
  rcases p with ⟨x,y⟩
  cases b <;> cases y <;> rfl

theorem blank (b old : Bool) : install b (old,false) = (b,old) := by
  cases b <;> rfl

-- n writes of true followed by k writes of false, in the same edge order.
def sweep (xs : List Bool) (k : ℕ) :=
  List.replicate k false ++ (xs.map (fun _ => true)).drop k

theorem closedAfterSweep (xs : List Bool) (k : ℕ) (h : k ≤ xs.length) :
    k + (sweep xs k).count true = xs.length := by
  have he : xs.map (fun _ => true) = List.replicate xs.length true := by
    induction xs with
    | nil => rfl
    | cons a t ih => simp [List.replicate_succ]
  have hz : (List.replicate k false).count true = 0 := by
    clear h
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  simp [sweep, he, List.drop_replicate, hz]
  omega

theorem budget (n k : ℕ) (h : k < n) : n+k ≤ 2*n-1 := by omega

def detect (d : ℚ) := d^2*(1-d)/2
theorem detectable (d : ℚ) (lo : 0 < d) (hi : d < 1) : 0 < detect d := by
  have : 0 < 1-d := by linarith
  unfold detect
  positivity

theorem finite_return (d C N : ℚ) (lo : 0 < d) (hi : d < 1)
    (h : C*(1+d) < N*d^2*(1-d)) : C < N*(1-(1-d)^2 - 2*d/(1+d)) := by
  have hd : 0 < 1+d := by linarith
  have eq : N*(1-(1-d)^2 - 2*d/(1+d)) = N*d^2*(1-d)/(1+d) := by
    field_simp
    ring
  rw [eq, lt_div_iff₀ hd]
  exact h

end ClockRepair
