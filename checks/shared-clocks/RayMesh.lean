import Mathlib

/-! RayMesh. The contact law, trial clock and population interpretation
are in CLOCK_RAY_MESH.md. -/
namespace RayMesh

def cell (x r c : Bool) := (x ^^ r) ^^ c

theorem independent_order (x r c : Bool) : cell x r c = cell x c r := by
  cases x <;> cases r <;> cases c <;> rfl

theorem undo (x r c : Bool) : cell (cell x r c) r c = x := by
  cases x <;> cases r <;> cases c <;> rfl

theorem lock (x r c : Bool) : cell x (!r) (!c) = cell x r c := by
  cases x <;> cases r <;> cases c <;> rfl

def rect (a b c d : Bool) := ((a ^^ b) ^^ c) ^^ d

theorem invariant (a b c d r s t u : Bool) :
    rect (cell a r t) (cell b r u) (cell c s t) (cell d s u) = rect a b c d := by
  cases r <;> cases s <;> cases t <;> cases u <;>
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem reconstruct (a b c d : Bool) (h : rect a b c d = false) :
    cell d c (a ^^ b) = false := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def bit (a i : ℕ) := a / 2^i % 2 == 1

def weight (x m : ℕ) :=
  ((List.range 9).filter fun i => cell (bit x i) (bit m (i/3)) (bit m (3+i%3))).length

def counts (x : ℕ) : List ℕ :=
  let ws := (List.range 64).map (weight x)
  (List.range 10).map fun k => ws.count k

-- Least significant bit first. Rows are 100/100/011 and 100/010/110.
def openBoard := 1+8+128+256
def closedBoard := 1+16+64+128

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
theorem openCounts : counts openBoard = [2,0,0,12,18,18,12,0,0,2] := by
  decide +kernel

theorem closedCounts : counts closedBoard = [0,0,6,14,12,12,14,6,0,0] := by
  decide +kernel

/-- An odd multiple of a half turn flips the sign at every starting offset. -/
theorem odd_step (a d q : ℕ) (hd : 0 < d) :
    (a + d*(2*q+1))/d % 2 ≠ a/d % 2 := by
  rw [Nat.add_mul_div_left _ _ hd]
  omega

theorem separates :
    ((List.range 64).all fun n => n == 0 ||
      (List.range 6).any fun i => decide (n = 2^i*(2*(n/(2*2^i))+1))) = true := by
  decide +kernel

def phases (offset : Fin 6 → ℕ) (t : Fin 64) (i : Fin 6) : ℕ :=
  (offset i + t.val) / 2^i.val % 2

theorem schedule (offset : Fin 6 → ℕ) : Function.Injective (phases offset) := by
  have apart : ∀ t u : Fin 64, t.val < u.val → phases offset t ≠ phases offset u := by
    intro t u h eq
    have hh := separates
    rw [List.all_eq_true] at hh
    have hl := hh (u.val-t.val) (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq,
      List.mem_range] at hl
    rcases hl with hz|⟨i,hi,he⟩
    · omega
    let j : Fin 6 := ⟨i,hi⟩
    have hs := congrFun eq j
    unfold phases at hs
    have hu : offset j + u.val =
        (offset j+t.val)+2^j.val*(2*((u.val-t.val)/(2*2^j.val))+1) := by
      change u.val - t.val = 2^j.val*(2*((u.val-t.val)/(2*2^j.val))+1) at he
      omega
    rw [hu] at hs
    exact odd_step _ _ _ (by positivity) hs.symm
  intro t u eq
  rcases lt_trichotomy t.val u.val with h|h|h
  · exact False.elim (apart t u h eq)
  · exact Fin.ext h
  · exact False.elim (apart u t h eq.symm)

theorem provision :
    let s : ℚ := 14560/31
    387 < (239/250)*(s-64-27/31^2) ∧ (239/250)*(s-64) < 388 := by
  norm_num

theorem release (l : ℝ) (hl : 387 < l) (hu : l < 388) (k : ℕ) :
    386 ≤ l-(7/2)*k ↔ k = 0 := by
  constructor
  · intro h
    by_contra hn
    have hk : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    linarith
  · rintro rfl
    simp
    linarith

def intervals : List (ℕ × ℕ) := [(4257,4291), (5003,5081), (5762,5889), (6514,6689), (7239,7458), (7921,8177), (8549,8833), (9115,9420), (9617,9933), (10054,10375)]

/-- Probability of first arrival from k bounded using upper mean h/10000. -/
def factor (k : ℕ) : ℚ :=
  let h : ℚ := (intervals.getD k (0,0)).2
  h * (9-k : ℚ) / (9000*(10000-h))

def barriers : ℕ → ℚ
  | 0 => 1
  | n+1 => factor (9-(n+1)) * barriers n


theorem pairBounds :
    barriers 2 + barriers 7 < 595/10^7 ∧
    barriers 3 + barriers 6 < 151/10^9 ∧
    barriers 4 + barriers 5 < 31/10^11 := by
  norm_num [barriers, factor, intervals, List.getD]

theorem singleTrial :
    let p : ℚ := (12*(595/10^7)+28*(151/10^9)+24*(31/10^11))/64
    22*p < (4/64)*(4/1000) := by norm_num

theorem repeated :
    (67:ℚ)*(595/10^7) < 4/1000 ∧
    60*(595/10^7) < (999/1000:ℚ)^64 * (4/1000) := by norm_num

end RayMesh
