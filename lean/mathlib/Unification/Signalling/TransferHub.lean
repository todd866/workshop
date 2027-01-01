import Unification.Signalling.TransferRecognition

/-! Can an intermediary finance the first round of comparisons? -/
namespace Unification.Signalling.TransferHub
open Lean.Grind Std TransferRecognition

-- Scores per family in units of 1/512, with common class factor removed.
def skip (s : Rat) := 480-96*s
def buy (s : Rat) := 441-21*s
def listen (s : Rat) := skip s + 15*s/2
def pays (s r : Rat) := skip s < (1-r)*listen s ∧ buy s < (1-r)*listen s

theorem uniform (k s r : Rat) (h : k*s = 1) :
    k * ((1-r)*listen s) = score k (1/2) 0 r (1/20) true false := by
  have := congrArg (fun w => w*r) h
  simp [listen, skip, score, alarm]
  grind

-- At higher collision rates even acting on silence cannot beat free purchase.
theorem silenceBuy (s r : Rat) (hs : 0 ≤ s) (top : s ≤ 1) (hr : 0 ≤ r) :
    (1-r)*(buy s-21*s/2) ≤ buy s := by
  have := Rat.mul_nonneg hr (show 0 ≤ buy s-21*s/2 by unfold buy; grind)
  grind

theorem peak (s r : Rat) (_hs : 0 ≤ s) (top : s ≤ 1) (h : pays s r) :
    r < 65/7233 := by
  have q : 0 < listen s := by unfold listen skip; grind
  by_cases b : r < 65/7233
  · exact b
  have := Rat.mul_nonneg (show 0 ≤ r-65/7233 by grind) (show 0 ≤ listen s by grind)
  unfold pays at h
  simp [listen, skip, buy] at this h
  grind

theorem first (n : Rat) (hn : 0 ≤ n) (whole : n ≤ 27 ∨ 28 ≤ n) :
    (∃ s r : Rat, 0 ≤ s ∧ s ≤ 1 ∧ pays s r ∧ 1/4 < n*r) ↔ 28 ≤ n := by
  constructor
  · rintro ⟨s,r,a,b,h,p⟩
    have := Rat.mul_nonneg hn (show 0 ≤ 65/7233-r by have := peak s r a b h; grind)
    grind
  · intro h
    exact ⟨13/25, 1/112+1/100000, by grind, by grind, by simp [pays, listen, buy, skip]; grind, by grind⟩

theorem market (s : Rat) (_hs : 0 ≤ s) (top : s ≤ 1) :
    (∃ r : Rat, pays s r ∧ 1/4 < 32*r) ↔ 320/699 < s ∧ s < 3008/5701 := by
  have pos : 0 < listen s := by unfold listen skip; grind
  constructor
  · rintro ⟨r,h,p⟩
    have := Rat.mul_pos (show 0 < r-1/128 by grind) pos
    unfold pays at h
    simp [listen, skip, buy] at this h
    grind
  · intro h
    let d := if skip s ≤ buy s then (1-1/128)*listen s-buy s else (1-1/128)*listen s-skip s
    have hd : 0 < d ∧ d ≤ (1-1/128)*listen s-skip s ∧ d ≤ (1-1/128)*listen s-buy s := by
      simp [d, listen, skip, buy]
      grind
    have bound := Rat.mul_nonneg (show 0 ≤ d by grind) (show 0 ≤ 480-listen s by unfold listen skip; grind)
    exact ⟨1/128+d/960, by unfold pays; grind, by grind⟩

-- With per-pair cost c, even the best distribution cannot beat this ceiling.
theorem screening (s r c n : Rat) (hs : 0 ≤ s) (top : s ≤ 1)
    (hn : 0 ≤ n) (h : pays s r) (cost : 65/7233 ≤ c) :
    n*r < 1/4+n*c := by
  have a := peak s r hs top h
  have := Rat.mul_nonneg hn (show 0 ≤ c-r by grind)
  grind

end Unification.Signalling.TransferHub
