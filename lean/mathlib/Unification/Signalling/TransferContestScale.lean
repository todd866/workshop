import Unification.Signalling.TransferSeating
namespace Unification.Signalling.TransferContestScale
open Unification.Signalling.TransferFounders Unification.Signalling.TransferRepertoire

theorem founder_prefix (a b c d : Int) (n : Nat) :
    sum n (fun i => founderGain840 a b c d ((i : Int) + 1) -
      sharerGain840 a b c d ((i : Int) + 1)) +
      founderGain840 a b c d ((n : Int) + 1) =
    840 * a * ((n : Int) + 1) + 20 * b * (n : Int) * ((n : Int) + 1) := by
  induction n with
  | zero =>
    simp only [sum]
    rw [show ((0 : Nat) : Int) = 0 by omega, show (0 : Int) + 1 = 1 by omega,
      (founder_algebra a b c d 0 0).1]; grind
  | succ n ih =>
    simp only [sum]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    have hstep := (founder_algebra a b c d 0 ((n : Int) + 1)).2.2.2.2.1
    rw [hcast]; grind

theorem founder_contest_scale (a b c d : Int) :
    sum 21 (fun i => founderGain840 a b c d ((i : Int) + 1) -
      sharerGain840 a b c d ((i : Int) + 1)) +
      founderGain840 a b c d 22 =
    840 * (22 * a + 11 * b) := by
  have h := founder_prefix a b c d 21
  rw [show ((21 : Nat) : Int) = 21 by omega, show (21 : Int) + 1 = 22 by omega] at h
  rw [h]; grind

theorem scalar_symmetry_potential (h : Nat → Int) (m : Nat → Nat → Int)
    (a b : Int) (ha : a = (h 1 - h 0) + (m 1 0 - m 0 0))
    (hb : b = (m 1 1 - m 0 1) - (m 1 0 - m 0 0)) (hsym : m 0 1 = m 1 0) :
    2 * a + b = 2 * (h 1 - h 0) + (m 1 1 - m 0 0) ∧
    2 * a + b = potential2 2 h m (fun i => if i = 1 then 1 else 0) -
      potential2 2 h m (fun i => if i = 0 then 1 else 0) := by
  simp [potential2, dot, quad, sum]; constructor <;> grind

-- Denominator after clearing the product of local upward factors.
def lenI : List Int → Int
  | [] => 0
  | _ :: ds => lenI ds + 1
def prodPos (b : Int) : List Int → Int
  | [] => 1
  | d :: ds => (b + d) * prodPos b ds
def moranDen (b : Int) : List Int → Int
  | [] => 1
  | d :: ds => (b + d) * prodPos b ds + (b - d) * moranDen b ds
theorem moran_neutral (b : Int) (ds : List Int) (h0 : ∀ x ∈ ds, x = 0) : moranDen b ds = (lenI ds + 1) * prodPos b ds := by
  induction ds with
  | nil => simp only [moranDen, lenI, prodPos]; grind
  | cons d ds ih => simp only [moranDen, lenI, prodPos, ih (fun x hx => h0 x (by simp [hx])), h0 d (by simp)]; grind
theorem moran_bias (b : Int) (ds : List Int) (h : ∀ x ∈ ds, 0 < x ∧ x < b) :
    0 ≤ lenI ds ∧ 0 < prodPos b ds ∧ 0 < moranDen b ds ∧ moranDen b ds ≤ (lenI ds + 1) * prodPos b ds ∧
    (ds ≠ [] → moranDen b ds < (lenI ds + 1) * prodPos b ds) := by
  induction ds with
  | nil => simp only [lenI, prodPos, moranDen]; exact ⟨by omega, by omega, by omega, by omega, fun hne => False.elim (hne rfl)⟩
  | cons d ds ih =>
    have ⟨hd0, hdb⟩ := h d (by simp); have ⟨hl, hp, hm, hle, _⟩ := ih (fun x hx => h x (by simp [hx]))
    have h1 := Int.mul_pos (show 0 < b + d by omega) hp; have h2 := Int.mul_pos (show 0 < b - d by omega) hm
    have h3 := Int.mul_nonneg (show 0 ≤ b - d by omega) (show 0 ≤ (lenI ds + 1) * prodPos b ds - moranDen b ds by omega)
    have h4 := Int.mul_pos (show 0 < 2 * d by omega) (Int.mul_pos (show 0 < lenI ds + 1 by omega) hp)
    have e : (lenI ds + 1 + 1) * ((b + d) * prodPos b ds) - ((b + d) * prodPos b ds + (b - d) * moranDen b ds) =
        (b - d) * ((lenI ds + 1) * prodPos b ds - moranDen b ds) + 2 * d * ((lenI ds + 1) * prodPos b ds) := by grind
    simp only [lenI, prodPos, moranDen]; exact ⟨by omega, h1, by omega, by omega, fun _ => by omega⟩
end Unification.Signalling.TransferContestScale
