import Unification.Signalling.TransferRepertoire
namespace Unification.Signalling.TransferMisreading
open Unification.Signalling.TransferRepertoire
def channel (n : Nat) (a b : Int) (pi s : Nat → Int) (i : Nat) : Int := a * s i + b * dot n pi s
def channelAdj (n : Nat) (a b : Int) (pi w : Nat → Int) (j : Nat) : Int := a * w j + b * pi j * sum n w
theorem channel_adjoint (n : Nat) (a b : Int) (pi r w : Nat → Int) :
    dot n (channel n a b pi r) w = dot n r (channelAdj n a b pi w) := by
  have hL : dot n (channel n a b pi r) w = a * dot n r w + (b * dot n pi r) * sum n w := by
    simp only [dot, channel]
    have e : sum n (fun i => (a * r i + b * sum n (fun j => pi j * r j)) * w i) =
        sum n (fun i => a * (r i * w i) + (b * sum n (fun j => pi j * r j)) * w i) := by apply sum_congr; intro i _; grind
    rw [e, sum_add, sum_mul_left, sum_mul_left]
  have hR : dot n r (channelAdj n a b pi w) = a * dot n r w + dot n pi r * (b * sum n w) := by
    simp only [dot, channelAdj]
    have e : sum n (fun j => r j * (a * w j + b * pi j * sum n w)) =
        sum n (fun j => a * (r j * w j) + (pi j * r j) * (b * sum n w)) := by apply sum_congr; intro j _; grind
    rw [e, sum_add, sum_mul_left, sum_mul_right]
  rw [hL, hR]; grind

def qeval (a b c q d : Int) : Int := a * q * q + b * q * d + c * d * d
def bmid2 (a b c l r k : Int) : Int := 2 * a * l * r + b * (l + r) * k + 2 * c * k * k
theorem score_quad (q d pi w0 w1 s0 s1 : Int) :
    q * (w0 * d + w1 * q) + (d - q) * pi * (s0 * d + s1 * q) =
    qeval (w1 - pi * s1) (w0 + pi * (s1 - s0)) (pi * s0) q d := by unfold qeval; grind
theorem bernstein_decomp (a b c l r k q d : Int) :
    ((r - l) * k) * ((r - l) * k) * qeval a b c q d =
      qeval a b c l k * ((r * d - q * k) * (r * d - q * k)) +
      bmid2 a b c l r k * ((r * d - q * k) * (q * k - l * d)) +
      qeval a b c r k * ((q * k - l * d) * (q * k - l * d)) := by unfold qeval bmid2; grind

theorem quad_pos_on_interval (a b c l r k q d : Int)
    (hlr : l < r) (hk : 0 < k) (hd : 0 < d) (hlo : l * d ≤ q * k) (hhi : q * k ≤ r * d)
    (hb0 : 0 < qeval a b c l k) (hb1 : 0 ≤ bmid2 a b c l r k) (hb2 : 0 < qeval a b c r k) :
    0 < qeval a b c q d := by
  have heq := bernstein_decomp a b c l r k q d
  have hu : 0 ≤ r * d - q * k := by omega
  have hv : 0 ≤ q * k - l * d := by omega
  have huv : 0 < (r - l) * d := Int.mul_pos (by omega) hd
  have hsum : (r * d - q * k) + (q * k - l * d) = (r - l) * d := by grind
  have h1 := Int.mul_nonneg hb1 (Int.mul_nonneg hu hv)
  have hrhs : 0 < ((r - l) * k) * ((r - l) * k) * qeval a b c q d := by
    by_cases hu0 : 0 < r * d - q * k
    · have h0 := Int.mul_pos hb0 (Int.mul_pos hu0 hu0); have h2 := Int.mul_nonneg (show 0 ≤ qeval a b c r k by omega) (Int.mul_nonneg hv hv); omega
    · have hv0 : 0 < q * k - l * d := by omega
      have h2 := Int.mul_pos hb2 (Int.mul_pos hv0 hv0); have h0 := Int.mul_nonneg (show 0 ≤ qeval a b c l k by omega) (Int.mul_nonneg hu hu); omega
  by_cases hq : 0 < qeval a b c q d
  · exact hq
  · have hsk : 0 ≤ (r - l) * k := Int.mul_nonneg (by omega) (by omega)
    have hn := Int.mul_nonneg (Int.mul_nonneg hsk hsk) (show 0 ≤ -qeval a b c q d by omega); rw [Int.mul_neg] at hn; omega

theorem quad_neg_on_interval (a b c l r k q d : Int)
    (hlr : l < r) (hk : 0 < k) (hd : 0 < d) (hlo : l * d ≤ q * k) (hhi : q * k ≤ r * d)
    (hb0 : qeval a b c l k < 0) (hb1 : bmid2 a b c l r k ≤ 0) (hb2 : qeval a b c r k < 0) :
    qeval a b c q d < 0 := by
  have e0 (x y : Int) : qeval (-a) (-b) (-c) x y = -qeval a b c x y := by unfold qeval; grind
  have e1 : bmid2 (-a) (-b) (-c) l r k = -bmid2 a b c l r k := by unfold bmid2; grind
  have h := quad_pos_on_interval (-a) (-b) (-c) l r k q d hlr hk hd hlo hhi (by rw [e0]; omega) (by omega) (by rw [e0]; omega)
  rw [e0] at h; omega
end Unification.Signalling.TransferMisreading
