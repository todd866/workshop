import Unification.Signalling.TransferTrial

/-! Fixed stock, two ages. All probabilities have explicit integer scales. -/
namespace Unification.Signalling.TransferAge

-- t/s is the fraction still fresh after one interval.
-- m and l are mature and fresh release probabilities in common units.
def recent (m l s t : Int) := m*s*s - (m-l)*s*t
def older (m l s t : Int) := m*s*s - (m-l)*t*t

theorem gap (m l s t : Int) :
    older m l s t - recent m l s t = (m-l)*t*(s-t) := by
  unfold older recent
  grind

theorem peak (m l s t : Int) (h : l < m) :
    4*(older m l s t - recent m l s t) ≤ (m-l)*s*s := by
  rw [gap]
  have sq : 0 ≤ (s-2*t)*(s-2*t) := by
    by_cases a : 0 ≤ s-2*t
    · exact Int.mul_nonneg a a
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have := Int.mul_nonneg (show 0 ≤ m-l by omega) sq
  grind

-- Given equally likely histories, guess older on release and recent otherwise.
-- d is the probability denominator. The two correct masses add.
theorem decision (d a b : Int) (h : a ≤ b) :
    max a b + max (d-a) (d-b) = d + (b-a) := by omega

-- c/r is the price per released unit relative to a correct answer.
-- Twice the gain over declining to read, with denominators cleared.
def net (m l s t r c : Int) :=
  r*(older m l s t - recent m l s t) -
  c*(older m l s t + recent m l s t)

theorem priceShift (m l s u v r c : Int) :
    net m l s u r c - net m l s v r c =
    (m-l)*(u-v)*((r+c)*s-(r-c)*(u+v)) := by
  unfold net older recent
  grind

theorem optimum (m l s u v r c : Int) (h : l ≤ m) (cheap : c ≤ r)
    (vertex : 2*(r-c)*u = (r+c)*s) :
    net m l s v r c ≤ net m l s u r c := by
  have a : 0 ≤ (u-v)*(u-v) := by
    by_cases z : 0 ≤ u-v
    · exact Int.mul_nonneg z z
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have k := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ m-l by omega)
    (show 0 ≤ r-c by omega)) a
  have e := priceShift m l s u v r c
  rw [← vertex] at e
  grind

-- A single shared maturity state. The reader may use any number of
-- releases. Given maturity its probability of guessing older is a/d
-- if fresh and b/d if mature, independent of history.
theorem shared (s t d a b : Int) (ht : 0 ≤ t) (hs : t ≤ s)
    (hd : 0 < d) (ha : 0 ≤ a) (hb : b ≤ d) :
    4*((s*t*(d-a) + (s*s-s*t)*(d-b)) +
      (t*t*a + (s*s-t*t)*b)) ≤ 5*d*s*s := by
  have k := Int.mul_le_mul_of_nonneg_left (show b-a ≤ d by omega)
    (Int.mul_nonneg ht (show 0 ≤ s-t by omega))
  have p := peak d 0 s t (by omega : 0 < d)
  unfold older recent at p
  grind

end Unification.Signalling.TransferAge
