import Unification.Signalling.TransferValley

namespace Unification.Signalling.TransferForaging

open Unification.Signalling.TransferSlots
open Unification.Signalling.TransferValley

/-- Number of consecutive probes along the all-empty branch of a plan. -/
def emptyDepth : Plan → Nat
  | .share => 0
  | .refuse => 0
  | .probe a _ => emptyDepth a + 1

/-- Deterministic cutoff plan: probe up to `k` empty draws, sharing on any hit or at cutoff. -/
def cutoffPlan : Nat → Plan
  | 0 => .share
  | k + 1 => .probe (cutoffPlan k) .share

/-- Depth-3 selective plan: share on any full slot among the first 3 probes, refuse after 3 empties. -/
def selectivePlan3 : Plan :=
  .probe (.probe (.probe .refuse .share) .share) .share

/-- After the first hit, further probes only spend resources.
The argument s holds the prefix, most recent outcome first. -/
def extra (cost : List Slot → Int) (s : List Slot) : Plan → Int
  | .share | .refuse => 0
  | .probe a b => cost s + extra cost (.empty :: s) a + extra cost (.full :: s) b

theorem extra_nonneg (cost : List Slot → Int) (h : ∀ s, 0 ≤ cost s)
    (s : List Slot) (p : Plan) : 0 ≤ extra cost s p := by
  induction p generalizing s with
  | share | refuse => exact Int.le_refl _
  | probe a b ha hb =>
    rw [extra]
    exact Int.add_nonneg (Int.add_nonneg (h s) (ha _)) (hb _)

/-- The packet is paid once, at its first discovery. Both costs and
rewards here include the probability of reaching the corresponding node. -/
def increment (r w : Nat → Int) (c : Int) (n : Nat) : Int :=
  r n * (w n - w (n+1)) - c * w n

def cutoff (inc : Nat → Int) (n : Nat) : Nat → Int
  | 0 => 0
  | k+1 => inc n + cutoff inc (n+1) k

def search (inc : Nat → Int) (cost : List Slot → Int) (n : Nat) : Plan → Int
  | .share | .refuse => 0
  | .probe a b => inc n + search inc cost (n+1) a -
      extra cost (.full :: List.replicate n .empty) b

theorem search_bound (inc : Nat → Int) (cost : List Slot → Int)
    (h : ∀ s, 0 ≤ cost s) (n : Nat) (p : Plan) :
    search inc cost n p ≤ cutoff inc n (emptyDepth p) := by
  induction p generalizing n with
  | share | refuse => exact Int.le_refl _
  | probe a b ha _ =>
    rw [search, emptyDepth, cutoff]
    have := extra_nonneg cost h (.full :: List.replicate n .empty) b
    have := ha (n+1)
    omega

theorem cutoff_attained (inc : Nat → Int) (cost : List Slot → Int) (n k : Nat) :
    search inc cost n (cutoffPlan k) = cutoff inc n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [cutoffPlan, search, extra, ih, cutoff, Int.sub_zero]

theorem three_step_editPath :
    EditPath (cutoffPlan 0) selectivePlan3
      [cutoffPlan 0, cutoffPlan 1, cutoffPlan 2, selectivePlan3] :=
  .cons (Edit.split (p := .share) (a := .share) (b := .share) trivial trivial trivial)
    (.cons (.probeEmpty (Edit.split (p := .share) (a := .share) (b := .share) trivial trivial trivial))
      (.cons (.probeEmpty (.probeEmpty (Edit.split (p := .share) (a := .refuse) (b := .share) trivial trivial trivial)))
        (.single selectivePlan3)))

theorem search_then_read (inc : Nat → Int) (cost : List Slot → Int)
    (gain : Int) (h0 : 0 < inc 0) (h1 : 0 < inc 1)
    (hg : -inc 2 < gain) :
    let f := search inc cost 0
    f (cutoffPlan 0) < f (cutoffPlan 1) ∧
    f (cutoffPlan 1) < f (cutoffPlan 2) ∧
    f (cutoffPlan 2) < f selectivePlan3 + gain := by
  simp [cutoffPlan, selectivePlan3, search, extra]
  omega

end Unification.Signalling.TransferForaging
