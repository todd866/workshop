import Unification.Signalling.EchoReportWindow

/-! Transfer a bounded share within each pair using the same encounter
that produces a report. The two trait counts can then covary. -/
namespace Unification.Signalling.EchoProceeds
open Lean.Grind Std

variable {R : Type} [CommRing R]

theorem balanced (a : R) : (1+a)+(1-a) = 2 := by grind

-- X and Y include the mean weights of this pair. A centred transfer t
-- changes them according to the two differences of carrier indicators.
theorem centred (x y i j t : R) :
    (x+i*t)*(y+j*t) = x*y + (x*j+y*i)*t + i*j*t^2 := by grind

-- A positive contribution requires an individual with both traits.
-- A negative contribution requires at least two trait occurrences.
theorem flags (x y a b : Int)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    -(x+y+a+b) ≤ 2*((x-a)*(y-b)) ∧ (x-a)*(y-b) ≤ x*y+a*b := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

-- Adjust the single-count coefficient to pay for negative covariance.
theorem compensate (u v a f loss s : R)
    (h : u*(1-a) = v*f-loss) :
    (u*a+v*f)*s-loss*s = u*s := by grind

-- Counts in millionths with common denominator z. Silence and
-- reproductive weight are allowed to depend on the very same event.
theorem ten (d f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 z : Int)
    (hz : 0 < z) (hd : 0 ≤ d) (h1 : 1000*f1 ≤ 406*d)
    (h2 : 1000*f2 ≤ 517*f1+43000*z)
    (h3 : 1000*f3 ≤ 517*f2+43000*z)
    (h4 : 1000*f4 ≤ 517*f3+43000*z)
    (h5 : 1000*f5 ≤ 517*f4+43000*z)
    (h6 : 1000*f6 ≤ 517*f5+43000*z)
    (h7 : 1000*f7 ≤ 517*f6+43000*z)
    (h8 : 1000*f8 ≤ 517*f7+43000*z)
    (h9 : 1000*f9 ≤ 517*f8+43000*z)
    (h10 : 1000*f10 ≤ 517*f9+43000*z) :
    10000*f10 ≤ 11*d+900000*z := by omega

theorem advantage (d f fixed z : Int) (hz : 0 < z)
    (silent : 10000*f ≤ 11*d+900000*z)
    (drift : 152800000*z ≤ 33977*d+86700*f)
    (control : fixed ≤ 4248*z) :
    fixed < 4255*z ∧ 4255*z < d := by omega

end Unification.Signalling.EchoProceeds
