import Unification.Signalling.TransferInvasion

namespace Unification.Signalling.TransferFrequency

-- One focal shock u and the sum y of all other shocks.
theorem extraLoss (x y u : Int) :
    (x+y+u)*(x+y+u) - (x+y)*(x+y) =
    (x+u)*(x+u) - x*x + 2*u*y := by grind

-- Contract the two singled-out coordinates against the remaining
-- exchangeable positions. p,q and u,v are the two rows' selected
-- entries, w is the dot product on the remaining positions.
theorem contraction (p q u v w a b c d e : Int) :
    a*(p*u+q*v) + b*(p*v+q*u) +
      c*((p+q)*(-u-v)+(-p-q)*(u+v)) + d*w + e*((-p-q)*(-u-v)-w) =
    a*(p*u+q*v) + b*(p*v+q*u) + (e-2*c)*(p*u+q*v+p*v+q*u) +
      (d-e)*w := by grind

-- Gain at frequency m/n, after scaling all payoffs to integers.
-- The preceding module's pooling score applies to both coefficients.
open TransferInvasion in
theorem poolFrequency (v g a b m n r t : Int) :
    score (n*v+m*a) (n*g+m*b) r t =
      n*score v g r t + m*score a b r t := by
  unfold score
  grind

def gain (a b m n : Int) := a*n + b*m

theorem crossing (a b m n : Int) :
    0 < gain a b m n ↔ (-a)*n < b*m := by
  unfold gain
  rw [Int.neg_mul]
  omega

-- Under proportional reproduction the updated share is
-- m*f / (m*f + (n-m)*h). Compare it with m/n.
theorem increase (f h m n : Int) (pos : 0 < m) (rare : m < n) :
    m*(m*f+(n-m)*h) < n*(m*f) ↔ h < f := by
  have eq : n*(m*f) - m*(m*f+(n-m)*h) = m*(n-m)*(f-h) := by grind
  have hp := Int.mul_pos pos (show 0 < n-m by omega)
  constructor
  · intro hh
    by_cases h' : h < f
    · exact h'
    have ha := Int.mul_nonneg (show 0 ≤ m*(n-m) by omega) (show 0 ≤ h-f by omega)
    have hb : m*(n-m)*(h-f) = -(m*(n-m)*(f-h)) := by grind
    omega
  · intro hh
    have := Int.mul_pos hp (show 0 < f-h by omega)
    omega

theorem persistence (a b m n u v : Int) (slope : 0 < b)
    (hn : 0 < n) (hv : 0 < v) (up : m*v < u*n)
    (start : 0 < gain a b m n) : 0 < gain a b u v := by
  have eq : n*gain a b u v = v*gain a b m n + b*(u*n-m*v) := by
    unfold gain
    grind
  have first := Int.mul_pos hv start
  have next := Int.mul_pos slope (show 0 < u*n-m*v by omega)
  by_cases h : 0 < gain a b u v
  · exact h
  have := Int.mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ -gain a b u v by omega)
  rw [Int.mul_neg] at this
  omega

end Unification.Signalling.TransferFrequency
