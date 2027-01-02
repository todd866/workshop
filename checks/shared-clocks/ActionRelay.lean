import ActionRadar

namespace ActionRelay
open ActionRadar

-- A single second-harmonic port couples charges q and 2q.
theorem uniquePartner (q r s : ℕ) (h : q * 2 = r) (h' : q * 2 = s) :
    r = s := h.symm.trans h'

theorem adjacent (q : ℕ) (hq : 0 < q) (i j : ℕ) :
    2*(q*2^i) = q*2^j ↔ i+1 = j := by
  rw [show 2*(q*2^i) = q*2^(i+1) by ring, mul_right_inj' hq.ne']
  exact (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).injective.eq_iff

-- One packet at one slot. The remote bit is read without changing it.
def advance {p : ℕ} [NeZero p] (gate : ZMod p) :
    Equiv.Perm (ZMod p × Bool × Bool) where
  toFun := fun (i,b,c) => (i+1, b, if i = gate then xor b c else c)
  invFun := fun (i,b,c) => (i-1, b, if i-1 = gate then xor b c else c)
  left_inv := by
    rintro ⟨i,b,c⟩
    by_cases h : i = gate <;> cases b <;> cases c <;> simp [h]
  right_inv := by
    rintro ⟨i,b,c⟩
    by_cases h : i-1 = gate <;> cases b <;> cases c <;> simp [h] <;> rw [← h, sub_add_cancel]

theorem trajectory (p : ℕ) [NeZero p] (g : ZMod p) (b c : Bool) (n : ℕ) :
    ((advance g)^[n] (0,b,c)).1 = (n : ZMod p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((advance g)^[n] (0,b,c)).1 + 1 = _
    simp [ih]

theorem firstReturn (p : ℕ) [NeZero p] (g : ZMod p) (b c : Bool) (n : ℕ) :
    ((advance g)^[n] (0,b,c)).1 = 0 ↔ p ∣ n := by
  rw [trajectory, ZMod.natCast_eq_zero_iff]

-- Both endpoints require a common proper duration a per passage.
noncomputable def delay (a y z : ℝ) := a*(y+z)

theorem opticalSlope (a y z : ℝ) (ha : 0 < a) (h : y = 2*z) :
    z-y = -(1/(3*a))*delay a y z := by
  unfold delay
  rw [h]
  field_simp
  ring

theorem chain (X Y : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (h : ∀ i, Y i = 2*Y (i+1))
    (step : ∀ i, X (i+1) = X i + delay a (Y i) (Y (i+1))) (n : ℕ) :
    Y n = Y 0 + (-(1/(3*a)))*(X n-X 0) := by
  induction n with
  | zero => ring
  | succ n ih =>
    rw [step]
    linarith [opticalSlope a _ _ ha (h n)]

theorem interpolate (X Y : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (h : ∀ i, Y i = 2*Y (i+1))
    (step : ∀ i, X (i+1) = X i + delay a (Y i) (Y (i+1))) :
    ∃ f : ℝ → ℝ, (∀ n, f (X n) = Y n) ∧ (∀ x, scalar f x = -2/(9*a^2)) := by
  refine ⟨fun x => (Y 0 + X 0/(3*a)) + (-(1/(3*a)))*x, ?_, ?_⟩
  · intro n
    rw [chain X Y a ha h step n]
    ring
  · intro x
    rw [opticalAdS]
    ring

theorem edgeRatio (a y z w : ℝ) (hy : y = 2*z) (hz : z = 2*w) :
    delay a y z = 2 * delay a z w := by
  unfold delay
  rw [hy,hz]
  ring

theorem inverse (a y z : ℝ) (ha : 0 < a)
    (h : z-y = -(1/(3*a))*delay a y z) : y = 2*z := by
  unfold delay at h
  field_simp at h
  linarith

theorem packet (p : ℕ) [NeZero p] (j : ℕ) (hj : j < p)
    (b c : Bool) (n : ℕ) (hn : n ≤ p) :
    ((advance (j : ZMod p))^[n] (0,b,c)) =
      ((n:ZMod p), b, if j < n then xor b c else c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have eq : ((n:ZMod p) = (j:ZMod p)) ↔ n = j := by
      constructor
      · intro h
        have t := congrArg ZMod.val h
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (show n < p by omega)] using t
      · rintro rfl
        rfl
    change ((n:ZMod p)+1, b, if (n:ZMod p) = (j:ZMod p) then
      xor b (if j < n then xor b c else c) else (if j < n then xor b c else c)) = _
    simp only [eq, Nat.cast_succ]
    split_ifs <;> first | rfl | omega

theorem roundTrip (p : ℕ) [NeZero p] (j : ℕ) (hj : j < p) (b c : Bool) :
    ((advance (j : ZMod p))^[p] (0,b,c)) = (0,b,xor b c) := by
  rw [packet p j hj b c p le_rfl]
  simp [hj]

theorem globalControl (h : ℝ) (hh : 0 < h) (n : ℕ) :
    Real.exp ((-Real.log 2/h)*(n*h)) = (1/2:ℝ)^n ∧
    scalar (fun x => Real.exp ((-Real.log 2/h)*x)) (n*h) = 0 := by
  refine ⟨?_, opticalFlat _ _⟩
  rw [show (-Real.log 2/h)*(n*h) = n*(-Real.log 2) by field_simp,
    Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2), one_div]

theorem bypass (a y z w : ℝ) (ha : 0 < a) (hz : 0 < z) :
    delay a y w < delay a y z + delay a z w := by
  unfold delay
  nlinarith [mul_pos ha hz]

theorem noOrderedLine (a y z w u v r : ℝ) (ha : 0 < a) (hz : 0 < z)
    (left : v-u = delay a y z) (right : r-v = delay a z w) :
    r-u ≠ delay a y w := by
  linarith [bypass a y z w ha hz]

theorem service (q tick slots : ℝ) (h : 0 < q) (finish : q * slots = tick) :
    slots = tick * (1/q) := by
  rw [← finish]
  field_simp

theorem repeatPacket (p : ℕ) [NeZero p] (j : ℕ) (hj : j < p) (b c : Bool) :
    ((advance (j : ZMod p))^[p+p] (0,b,c)) = (0,b,c) := by
  rw [Function.iterate_add_apply, roundTrip p j hj, roundTrip p j hj]
  cases b <;> cases c <;> rfl
end ActionRelay
