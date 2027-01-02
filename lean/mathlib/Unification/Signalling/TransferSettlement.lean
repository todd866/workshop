import Unification.Signalling.TransferSolvency

namespace Unification.Signalling.TransferSettlement

def settle (cap raw : Int) := min cap (max 0 raw)
def spill (cap raw : Int) := max 0 (raw - cap)
def shortfall (raw : Int) := max 0 (-raw)

theorem balance (cap raw : Int) (hc : 0 ≤ cap) :
    settle cap raw + spill cap raw = raw + shortfall raw := by
  unfold settle spill shortfall
  omega

/-- The two assignments have identical total credits. -/
theorem spill_order (cap lo hi credit : Int) (h : lo ≤ hi) (hp : 0 ≤ credit) :
    spill cap (lo + credit) + spill cap hi ≤
      spill cap lo + spill cap (hi + credit) := by
  unfold spill
  omega

theorem spill_strict (cap lo hi credit : Int) (h : lo < hi) (hp : 0 < credit)
    (hl : lo < cap) (hh : cap < hi + credit) :
    spill cap (lo + credit) + spill cap hi <
      spill cap lo + spill cap (hi + credit) := by
  unfold spill
  omega

structure Ledger where
  cash : Int
  lost : Int
  unpaid : Int

def post (cap : Int) (b : Ledger) (d : Int) : Ledger :=
  ⟨settle cap (b.cash + d), b.lost + spill cap (b.cash + d),
    b.unpaid + shortfall (b.cash + d)⟩

theorem account (cap : Int) (hc : 0 ≤ cap) (b : Ledger) (ds : List Int) :
    let final := ds.foldl (post cap) b
    final.cash + final.lost - final.unpaid = b.cash + b.lost - b.unpaid + ds.sum := by
  induction ds generalizing b with
  | nil => simp
  | cons d ds ih =>
    have step := balance cap (b.cash + d) hc
    have tail := ih (post cap b d)
    simp only [List.foldl_cons, List.sum_cons]
    simp only [post] at tail ⊢
    omega

end Unification.Signalling.TransferSettlement
