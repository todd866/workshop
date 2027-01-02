import Unification.Signalling.TransferFounders
namespace Unification.Signalling.TransferSeating
def shockSum : List Int → Int
  | [] => 0
  | d :: ds => d + shockSum ds
def indivSq (x : Int) : List Int → Int
  | [] => 0
  | d :: ds => ((x + d) * (x + d) - x * x) + indivSq x ds
def pairProd : List Int → Int
  | [] => 0
  | d :: ds => d * shockSum ds + pairProd ds
theorem square_step (x d s : Int) : (x + (d + s)) * (x + (d + s)) - x * x =
    ((x + d) * (x + d) - x * x) + ((x + s) * (x + s) - x * x) + 2 * d * s := by grind
theorem square_expand (x : Int) (ds : List Int) :
    (x + shockSum ds) * (x + shockSum ds) - x * x = indivSq x ds + 2 * pairProd ds := by
  induction ds with
  | nil => simp only [shockSum, indivSq, pairProd]; grind
  | cons d ds ih =>
    simp only [shockSum, indivSq, pairProd]; rw [square_step x d (shockSum ds), ih]; grind
theorem seat_cost_split (w x : Int) (ds fs : List Int) :
    w * ((x + shockSum ds) * (x + shockSum ds) - x * x) + shockSum fs =
    (w * indivSq x ds + shockSum fs) + 2 * w * pairProd ds := by rw [square_expand x ds]; grind
def clusterGain1100 (pSum gSum k : Int) : Int := 418 * pSum + 31 * k * gSum
theorem clusterGain_props (p1 p2 g1 g2 k : Int) :
    22 * (38 * (p1 + p2)) + 62 * k * (g1 + g2) =
      2 * (clusterGain1100 p1 g1 k + clusterGain1100 p2 g2 k) ∧
    clusterGain1100 p1 g1 1 = TransferInvasion.score p1 g1 31 50 ∧
    clusterGain1100 g1 g1 22 = 1100 * g1 := by
  dsimp [clusterGain1100, TransferInvasion.score]; refine ⟨?_, ?_, ?_⟩ <;> grind
theorem negative_bound (p g k : Int) (hk : 1 ≤ k) (hg : g ≤ 0)
    (bound : 418*p+31*g < 0) : clusterGain1100 p g k < 0 := by
  have h := Int.mul_nonneg (show 0 ≤ k-1 by omega) (show 0 ≤ -g by omega)
  have e : clusterGain1100 p g k = 418*p+31*g-31*((k-1)*(-g)) := by
    unfold clusterGain1100
    grind
  omega
end Unification.Signalling.TransferSeating
