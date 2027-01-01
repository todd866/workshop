import Unification.Signalling.TransferQueue

/-! Local delay detection and clockwise migration on the repair menu. -/
namespace Unification.Signalling.TransferLocal
open TransferQueue

theorem detector (r : Nat) (xs : List Nat) (reading : Nat)
    (a : reading ≤ delay r xs + 14) (b : delay r xs ≤ reading + 14) :
    reading > 29*xs.length + 14 ↔ r ∈ xs := by
  rw [cost] at a b
  have h := List.count_eq_zero (a := r) (l := xs)
  by_cases m : r ∈ xs
  · have ne : xs.count r ≠ 0 := fun z => h.mp z m
    exact iff_of_true (by omega) m
  · have z := h.mpr m
    exact iff_of_false (by omega) m

-- Every occupied role retains one claimant. The remainder move one place.
def step (x : Nat → Nat) (r : Nat) :=
  min 1 (x r) + (x ((r+114)%115) - 1)

def run (x : Nat → Nat) : Nat → Nat → Nat
  | 0 => x
  | t+1 => step (run x t)

theorem trail (x : Nat → Nat) (t r : Nat) (hr : r < 115)
    (h : 2 ≤ run x t r) (k : Nat) (hk : k ≤ t) :
    1 ≤ run x t ((r+115-k%115)%115) := by
  induction t generalizing r k with
  | zero =>
    have : (r+115-k%115)%115 = r := by omega
    rw [this]
    omega
  | succ t ih =>
    cases k with
    | zero =>
      have : (r+115-0%115)%115 = r := by omega
      rw [this]
      omega
    | succ k =>
      have prev : 2 ≤ run x t ((r+114)%115) := by
        rw [run, step] at h
        omega
      have a := ih _ (by omega) prev k (by omega)
      have e : (r+115-(k+1)%115)%115 =
          ((r+114)%115+115-k%115)%115 := by omega
      rw [e, run, step]
      omega

def mass (x : Nat → Nat) (n : Nat) := ((List.range n).map x).sum

theorem add (x : Nat → Nat) (n : Nat) : mass x (n+1) = mass x n + x n := by
  simp [mass, List.range_succ]

theorem balance (x : Nat → Nat) (n : Nat) (hn : n ≤ 115) :
    mass (step x) n + (x ((n+114)%115) - 1) = mass x n + (x 114 - 1) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have e : (n+1+114)%115 = n := by omega
    rw [add, add, e, step]
    specialize ih (by omega)
    omega

theorem conserved (x : Nat → Nat) (t : Nat) :
    mass (run x t) 115 = mass x 115 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have b := balance (run x t) 115 (by decide)
    change _ + (run x t 114 - 1) = _ at b
    rw [run, ← ih]
    omega

theorem settled (x : Nat → Nat) (total : mass x 115 = 115)
    (t : Nat) (ht : 114 ≤ t) (r : Nat) (hr : r < 115) :
    run x t r ≤ 1 := by
  apply Nat.le_of_not_gt
  intro h
  have full : ∀ j, j < 115 → 1 ≤ run x t j := by
    intro j hj
    have a := trail x t r hr (by omega) ((r+115-j)%115) (by omega)
    rwa [show (r+115-(r+115-j)%115%115)%115 = j by omega] at a
  have bound : ∀ n, n ≤ 115 → n + (if r < n then 1 else 0) ≤ mass (run x t) n := by
    intro n hn
    induction n with
    | zero => simp [mass]
    | succ n ih =>
      rw [add]
      specialize ih (by omega)
      have a := full n (by omega)
      split <;> split at ih <;> grind
  have b := bound 115 (by decide)
  rw [conserved, total, ite_eq_left hr] at b
  omega

-- Scale all money by q. Net margin per cue is m, after operating costs.
-- k elapsed cues contain at most 115*min(k,58) expensive requests.
theorem reserve (q m k requests : Nat) (margin : m ≤ 115*q)
    (a : requests ≤ 115*k) (b : requests ≤ 115*58) :
    2*q*requests ≤ 58*(115*q-m) + k*(115*q+m) := by
  have h := Nat.mul_le_mul_left (2*q) a
  have j := Nat.mul_le_mul_left (2*q) b
  rw [Nat.mul_sub, Nat.mul_add]
  by_cases hk : k ≤ 58
  · have e := Nat.mul_le_mul_right (115*q-m) hk
    rw [Nat.mul_sub, Nat.mul_sub] at e
    have u := Nat.mul_le_mul_left k margin
    have v := Nat.mul_le_mul_left 58 margin
    grind
  · have e := Nat.mul_le_mul_right (115*q+m) (show 58 ≤ k by omega)
    have v := Nat.mul_le_mul_left 58 margin
    grind

end Unification.Signalling.TransferLocal
