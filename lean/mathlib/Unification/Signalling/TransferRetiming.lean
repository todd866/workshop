import Unification.Signalling.TransferDepletion

/-! One randomly chosen family can redraw its slot on a depletion alarm. -/
namespace Unification.Signalling.TransferRetiming
open Lean.Grind Std TransferDepletion

def alarm (a b : Rat) := hit a b + falseMass a b

theorem reading (a b : Rat) :
    alarm a b = 13/50 + 21/50*a + 8/25*b := by
  simp [alarm, hit, falseMass]
  grind

-- A rival independently leaves a trace at a given source with chance p.
def occupied (p : Rat) : Nat → Rat
  | 0 => 0
  | j+1 => occupied p j + (1-occupied p j)*p

theorem bounds (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) (j : Nat) :
    0 ≤ occupied p j ∧ occupied p j ≤ 1 ∧ occupied p j ≤ j*p ∧
    (j = 0 ∨ p ≤ occupied p j) := by
  induction j with
  | zero => simp [occupied]; grind
  | succ j ih =>
    have := Rat.mul_nonneg (show 0 ≤ 1-occupied p j by grind) lo
    have := Rat.mul_nonneg (show 0 ≤ 1-occupied p j by grind) (show 0 ≤ 1-p by grind)
    have := Rat.mul_nonneg ih.1 lo
    have := Rat.mul_nonneg ih.1 (show 0 ≤ 1-p by grind)
    rw [occupied]
    grind

def load : Rat := 115/256
def slope : Rat := 9/20 - (19/100)*load

theorem localBound (j : Nat) :
    let a := occupied (3/10) j
    let b := occupied (1/5) j
    gain a b ≥ 39/10 - 1569/250*j ∧
    (load-j)*alarm a b ≤ load*(13/50)-slope*j := by
  have x := bounds (3/10) (by grind) (by grind) j
  have y := bounds (1/5) (by grind) (by grind) j
  dsimp only
  rw [reading]
  unfold slope load gain
  by_cases z : j = 0
  · subst j
    simp [occupied]
    grind
  have h : (1:Rat) ≤ j := by grind
  have := Rat.mul_nonneg (show 0 ≤ (j:Rat)-115/256 by grind)
    (show 0 ≤ 21/50*occupied (3/10) j+8/25*occupied (1/5) j-19/100 by grind)
  grind

-- m is twice the expected unordered pair count divided by 116.
def step (m : Rat) := m + (load*(13/50)-slope*m)/58

theorem finite (m : Nat → Rat) (initial : m 0 ≤ load)
    (drift : ∀ i, m (i+1) ≤ step (m i)) (t : Nat) (ht : t ≤ 64) :
    m t ≤ load - t*(11/20000) := by
  induction t with
  | zero => clear drift; simp; grind
  | succ t ih =>
    have := ih (by omega)
    have h := drift t
    clear drift initial ih
    unfold step slope load at h
    unfold load at *
    have h63 : t ≤ 63 := by omega
    have eq := congrArg (fun i : Nat => (i : Rat)) (show t + (63-t) = 63 by omega)
    have : (t:Rat) ≤ 63 := by grind
    grind

theorem surplus (m g : Rat) (hm : m ≤ load-64*(11/20000))
    (hg : 39/10-1569/250*m ≤ g) :
    3/50 < (347*g-TransferHub.skip (13/25))/348 := by
  unfold load at hm
  unfold TransferHub.skip
  grind

theorem persistent (m : Rat) (h : m ≤ load-64*(11/20000)) :
    step m ≤ load-64*(11/20000) := by
  unfold step slope load
  unfold load at h
  grind

theorem early (m g : Rat) (hm : m ≤ load) (hg : 39/10-1569/250*m ≤ g) :
    -(4/25) < (347*g-TransferHub.skip (13/25))/348 := by
  unfold load at hm
  unfold TransferHub.skip
  grind

theorem contract (earlyMean lateMean cost : Rat) (a : -(4/25) < earlyMean)
    (b : 3/50 < lateMean) (c : cost ≤ 1/200) :
    0 < 64*earlyMean+192*lateMean-256*cost := by grind

end Unification.Signalling.TransferRetiming
