import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! One local packet move, one conserved carrier. Graph classification in KIT_WALK.md. -/
namespace KitWalk
open Finset

theorem imbalance {k d lostOut lostIn total : ℤ}
    (hd : 1 ≤ d) (hk : 2 ≤ k) (hi : 0 ≤ lostIn) (ho : lostOut ≤ total)
    (flow : k*d - lostOut + lostIn ≤ 1) : 1 ≤ total := by
  nlinarith

theorem component_gap {n k used score : ℤ} (hk : 2 ≤ k)
    (hu : used ≤ n - 1) (hs : score ≤ used*k) : score ≤ n*k-2 := by
  nlinarith

theorem isolated_mean {n k scoreSum : ℝ} (hn : 0 < n) (hk : 2 ≤ k)
    (hs : scoreSum ≤ (n-1)*(n*k)) : scoreSum/n ≤ n*k-2 := by
  rw [div_le_iff₀ hn]
  nlinarith

/-- For any arc on a cycle, net entry minus exit equals the change of occupancy. -/
theorem slip {left right start finish : ℤ}
    (h : left - right = finish - start) (hs : 0 ≤ start ∧ start ≤ 1)
    (hf : 0 ≤ finish ∧ finish ≤ 1) : -1 ≤ left - right ∧ left - right ≤ 1 := by
  constructor <;> omega

/-- Excess over the score L-1, summed over all tagged states. -/
theorem tree_margin (L : ℕ) :
    (∑ j ∈ range (L+1), (2:ℝ)^j * (j+1-(L:ℝ))) = (L:ℝ)+1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have geom : (∑ j ∈ range (L+1), (2:ℝ)^j) = 2^(L+1) - 1 := by
      clear ih
      induction L with
      | zero => norm_num
      | succ n h => rw [sum_range_succ, h, pow_succ _ (n+1)]; ring
    rw [sum_range_succ]
    push_cast
    have eq (j : ℕ) : (2:ℝ)^j * (j+1-((L:ℝ)+1)) =
        2^j * ((j:ℝ)+1-L) - 2^j := by ring
    simp_rw [eq]
    rw [sum_sub_distrib, ih, geom]
    ring

theorem strict_win {score mass L : ℝ} (hm : 0 < mass) (hl : 0 ≤ L)
    (h : score - (L-1)*mass = L+1) : L-1 < score/mass := by
  rw [lt_div_iff₀ hm]
  linarith

/-- A trace records a carrier location and the signed net crossings of a cut.
An interior move has zero delta. Either direction is allowed. -/
inductive Trace {V : Type} (side : V → ℤ) (start : V) : V → ℤ → Prop
| init : Trace side start start 0
| step {v w : V} {z : ℤ} : Trace side start v z →
    Trace side start w (z + (side w - side v))

theorem telescope {V : Type} {side : V → ℤ} {start stop : V} {z : ℤ}
    (h : Trace side start stop z) : z = side stop - side start := by
  induction h with
  | init => simp
  | step _ ih => omega

theorem count_band {V : Type} {side : V → ℤ} {start stop : V} {i j : ℤ}
    (b : ∀ v, 0 ≤ side v ∧ side v ≤ 1)
    (h : Trace side start stop (i-j)) : -1 ≤ i-j ∧ i-j ≤ 1 :=
  slip (telescope h) (b _) (b _)

end KitWalk
