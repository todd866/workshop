import Unification.Signalling.TransferEnvelope

/-! Convexity envelope for a scaled blind quadratic potential over rational frequencies `p = n / d ∈ [0, 1]`. -/
namespace Unification.Signalling.TransferScarcity

/-- Blind potential at `p = n / d`, cleared of denominators by multiplying by `d^2`. -/
def blindPotential (a b n d : Int) : Int :=
  n * d * a + n * n * b

/-- Reader net payoff `v - c`, scaled by `d^2` to match `blindPotential`. -/
def readerPotential (v c d : Int) : Int :=
  d * d * (v - c)

theorem blindPotential_zero (a b d : Int) :
    blindPotential a b 0 d = 0 := by
  unfold blindPotential
  grind

theorem blindPotential_full (a b d : Int) :
    blindPotential a b d d = d * d * (a + b) := by
  unfold blindPotential
  grind

theorem reader_margin_decomp (v c a b n d : Int) :
    readerPotential v c d - blindPotential a b n d =
      d * (d - n) * (v - c) +
      d * n * ((v - c) - (a + b)) +
      n * (d - n) * b := by
  unfold readerPotential blindPotential
  grind

theorem reader_beats_blind (v c a b n d : Int)
    (hb : 0 ≤ b) (hn0 : 0 ≤ n) (hnd : n ≤ d) (hd : 0 < d)
    (h0 : 0 < v - c) (h1 : a + b < v - c) :
    blindPotential a b n d < readerPotential v c d := by
  have hdecomp := reader_margin_decomp v c a b n d
  have hcurv : 0 ≤ n * (d - n) * b :=
    Int.mul_nonneg (Int.mul_nonneg hn0 (by omega)) hb
  by_cases hn : n = 0
  · have hleft : 0 < d * (d - n) * (v - c) :=
      Int.mul_pos (Int.mul_pos hd (by omega)) h0
    have hright : 0 ≤ d * n * ((v - c) - (a + b)) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) hn0) (by omega)
    omega
  · have hleft : 0 ≤ d * (d - n) * (v - c) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have hright : 0 < d * n * ((v - c) - (a + b)) :=
      Int.mul_pos (Int.mul_pos hd (by omega)) (by omega)
    omega

theorem endpoints_necessary (v c a b : Int)
    (h : ∀ n d : Int, 0 ≤ n → n ≤ d → 0 < d →
      blindPotential a b n d < readerPotential v c d) :
    0 < v - c ∧ a + b < v - c := by
  have h0 := h 0 1 (by omega) (by omega) (by omega)
  have h1 := h 1 1 (by omega) (by omega) (by omega)
  have e0 : blindPotential a b 0 1 = 0 := by unfold blindPotential; grind
  have e1 : blindPotential a b 1 1 = a + b := by unfold blindPotential; grind
  have er : readerPotential v c 1 = v - c := by unfold readerPotential; grind
  rw [e0, er] at h0
  rw [e1, er] at h1
  exact ⟨h0, h1⟩

theorem reader_beats_blind_iff (v c a b : Int) (hb : 0 ≤ b) :
    (∀ n d : Int, 0 ≤ n → n ≤ d → 0 < d →
      blindPotential a b n d < readerPotential v c d) ↔
    (0 < v - c ∧ a + b < v - c) := by
  constructor
  · exact endpoints_necessary v c a b
  · intro h n d hn0 hnd hd
    exact reader_beats_blind v c a b n d hb hn0 hnd hd h.1 h.2

theorem reader_beats_blind_iff_max (v c a b : Int) (hb : 0 ≤ b) :
    (∀ n d : Int, 0 ≤ n → n ≤ d → 0 < d →
      blindPotential a b n d < readerPotential v c d) ↔
    max 0 (a + b) < v - c := by
  rw [reader_beats_blind_iff v c a b hb]
  constructor
  · intro h
    have h0 := h.1
    have h1 := h.2
    omega
  · intro h
    exact ⟨by omega, by omega⟩

end Unification.Signalling.TransferScarcity
