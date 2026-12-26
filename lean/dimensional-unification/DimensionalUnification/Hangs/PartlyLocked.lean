import Mathlib

/-!
# What is favoured is to be partly locked

`Favoured` finds that the stronger the coupling to a common mode, the lower the free energy. It takes it that coupling costs nothing. The author
(24 December 2026): "to lock a universe of stuff into a strong coupling mode, that's not favored. That's like a low dimensional thing and it's going to
be thermodynamically favored for it to flap freely to an extent." This file puts that cost in.

**The setting.** Of very many modes, a share `p` is locked to the common mode and the rest move freely. Per mode, in units of `kT`:
* `b p` is what the locking pays, for any way in which the modes help each other lock. All that is asked is that its slope is bounded, by `L`.
* `s` is the entropy that a mode gives up when it locks: the more ways it has to move, the larger.
* `binEntropy p` is the entropy of which modes are the locked ones.

`gain` is the sum, and what is favoured is its largest value: the lowest free energy.

* `exists_favoured`: some share is favoured.
* `favoured_partly`: **a favoured share is never all and never none.** However strong the coupling, some modes stay free. However weak it is, some
  lock.
* `favoured_weak`: **a favoured share is at most `exp (1 + L - s)`.** So the more freedom a mode has to give up, the smaller the share that locks.
* `favoured_to_zero`: with the coupling held, that share goes to zero as `s` grows, and by `favoured_partly` it never gets there.

**How this is meant.** The common mode stands for spacetime, and the share that is locked for how far things take part in it. Then a common mode that
is always there and always weak is what thermodynamics favours, because the whole has so many other ways to move. This is a reading of why gravity is
weak and not absent. It is not shown, and it gives no number.

**What is known already.** That entropy keeps an ordered phase from being perfectly ordered above absolute zero is textbook, and so is the form of
`gain` (Bragg and Williams 1934).

**What is taken.** Equilibrium at one temperature. That every mode gives up the same `s`. That the slope of `b` stays bounded as modes are added. For
gravity between many bodies in one place it does not: each new body adds to the pull on all the others. There the bound fails, and `Favoured.saturates`
is what is left. That is collapse. **Not shown.** What `s` and `b` are for the modes of the whole.
-/

namespace DimensionalUnification.Hangs.PartlyLocked

open Real Set Filter Topology

noncomputable section

variable {b : ℝ → ℝ} {L s p : ℝ}

/-- What is gained, for each mode, when the share `p` is locked: minus the free energy, in units of `kT`. -/
def gain (b : ℝ → ℝ) (s p : ℝ) : ℝ := b p - s * p + binEntropy p

/-- What locking pays has a slope of at most `L`. -/
def Bounded (b : ℝ → ℝ) (L : ℝ) : Prop := ∀ p ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1, |b p - b q| ≤ L * |p - q|

/-- **Favoured**: no other share gains more. -/
def Best (b : ℝ → ℝ) (s p : ℝ) : Prop := p ∈ Icc (0 : ℝ) 1 ∧ ∀ q ∈ Icc (0 : ℝ) 1, gain b s q ≤ gain b s p

/-- **THEOREM.** Some share is favoured. -/
theorem exists_favoured (hb : Bounded b L) (s : ℝ) : ∃ p, Best b s p := by
  have c : ContinuousOn b (Icc 0 1) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := L.toNNReal) fun p hp q hq => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq]
    exact (hb p hp q hq).trans (mul_le_mul_of_nonneg_right (le_coe_toNNReal L) (abs_nonneg _))
  obtain ⟨p, hp, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    ((c.sub (continuous_const.mul continuous_id).continuousOn).add binEntropy_continuous.continuousOn)
  exact ⟨p, hp, fun q hq => h hq⟩

theorem entropy_ge {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : q * log q⁻¹ ≤ binEntropy q := by
  have : 0 ≤ (1 - q) * log (1 - q)⁻¹ := mul_nonneg (by linarith) (log_nonneg (one_le_inv₀ (by linarith) |>.2 (by linarith)))
  rw [binEntropy]
  linarith

theorem entropy_le {q : ℝ} (h1 : q < 1) : binEntropy q ≤ q * log q⁻¹ + q := by
  have p1 : 0 < 1 - q := by linarith
  have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.2 p1)) p1.le
  rw [mul_sub, mul_inv_cancel₀ p1.ne'] at this
  rw [binEntropy]
  linarith

/-- A small enough share has more entropy than any bounded slope can cost. -/
theorem exists_small (M : ℝ) : ∃ q, 0 < q ∧ q < 1 ∧ M * q < binEntropy q := by
  have h1 : exp (-(|M| + 1)) < 1 := (exp_lt_exp.2 (by linarith [abs_nonneg M])).trans_eq exp_zero
  refine ⟨exp (-(|M| + 1)), exp_pos _, h1, lt_of_lt_of_le ?_ (entropy_ge (exp_pos _) h1)⟩
  rw [log_inv, log_exp, neg_neg, mul_comm]
  exact mul_lt_mul_of_pos_left (by linarith [le_abs_self M]) (exp_pos _)

/-- **THEOREM** (never all, never none). -/
theorem favoured_partly (hb : Bounded b L) (h : Best b s p) : 0 < p ∧ p < 1 := by
  obtain ⟨⟨p0, p1⟩, h⟩ := h
  constructor
  · refine p0.lt_of_ne fun e => ?_
    obtain ⟨q, q0, q1, hq⟩ := exists_small (L + s)
    have a := h q ⟨q0.le, q1.le⟩
    have c := (abs_le.1 (hb q ⟨q0.le, q1.le⟩ 0 ⟨le_rfl, zero_le_one⟩)).1
    rw [sub_zero, abs_of_pos q0] at c
    rw [← e, gain, gain, binEntropy_zero] at a
    linarith
  · refine p1.lt_of_ne fun e => ?_
    obtain ⟨q, q0, q1, hq⟩ := exists_small (L - s)
    have a := h (1 - q) ⟨by linarith, by linarith⟩
    have c := (abs_le.1 (hb (1 - q) ⟨by linarith, by linarith⟩ 1 ⟨zero_le_one, le_rfl⟩)).1
    rw [show 1 - q - 1 = -q by ring, abs_neg, abs_of_pos q0] at c
    rw [e, gain, gain, binEntropy_one, binEntropy_one_sub] at a
    linarith

/-- **THEOREM** (the more freedom there is to give up, the fewer lock). -/
theorem favoured_weak (hb : Bounded b L) (h : Best b s p) : p ≤ exp (1 + L - s) := by
  obtain ⟨p0, p1⟩ := favoured_partly hb h
  have a := h.2 0 ⟨le_rfl, zero_le_one⟩
  have c := (abs_le.1 (hb p h.1 0 ⟨le_rfl, zero_le_one⟩)).2
  rw [sub_zero, abs_of_pos p0] at c
  rw [gain, gain, binEntropy_zero] at a
  have e := entropy_le p1
  rw [log_inv] at e
  have : 0 ≤ p * (1 + L - s - log p) := by linarith
  exact (log_le_iff_le_exp p0).1 (by linarith [nonneg_of_mul_nonneg_right this p0])

/-- **THEOREM** (weak, and not absent). With the coupling held, the favoured share goes to zero as the freedom grows. -/
theorem favoured_to_zero (hb : Bounded b L) {f : ℝ → ℝ} (h : ∀ s, Best b s (f s)) : (∀ s, 0 < f s) ∧ Tendsto f atTop (𝓝 0) := by
  refine ⟨fun s => (favoured_partly hb (h s)).1, squeeze_zero (fun s => (h s).1.1) (fun s => favoured_weak hb (h s)) ?_⟩
  exact tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ (1 + L) tendsto_neg_atTop_atBot)

end

end DimensionalUnification.Hangs.PartlyLocked

#print axioms DimensionalUnification.Hangs.PartlyLocked.exists_favoured
#print axioms DimensionalUnification.Hangs.PartlyLocked.favoured_partly
#print axioms DimensionalUnification.Hangs.PartlyLocked.favoured_weak
#print axioms DimensionalUnification.Hangs.PartlyLocked.favoured_to_zero
