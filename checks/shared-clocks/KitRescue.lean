import Mathlib

namespace KitRescue

-- h = half the orbit size, w = number of equal signs.
def work (h w : ℤ) (different : Bool) : ℤ :=
  if different then 2*h-w-1 else w

theorem score (h w : ℤ) (d : Bool) :
    |work h w d + (if d then 1 else 0) - h| = |w-h| := by
  cases d
  · simp [work]
  · simp only [work, ite_true]
    rw [show 2*h-w-1+1-h = -(w-h) by ring, abs_neg]

theorem positive_work (h w : ℤ) (d : Bool) (hw : 0 ≤ w) (hm : w ≤ 2*h)
    (he : ∃ k : ℤ, w = 2*k)
    (hs : if d then w < 2*h else 0 < w) :
    1 ≤ work h w d ∧ work h w d ≤ 2*h := by
  obtain ⟨k, hk⟩ := he
  cases d <;> simp [work] at hs ⊢ <;> omega

-- A real error on the integrated reading moves the magnitude by at most its size.
theorem noisy (x e : ℝ) (he : |e| < 1) : |(|x+e| - |x|)| < 1 := by
  have h := abs_abs_sub_abs_le (x+e) x
  rw [add_sub_cancel_left] at h
  exact h.trans_lt he

theorem unique_score (x : ℝ) (i j : ℤ) (parity : ℝ)
    (hi : |x-(2*(i : ℝ)+parity)| < 1)
    (hj : |x-(2*(j : ℝ)+parity)| < 1) : i = j := by
  rw [abs_lt] at hi hj
  have h : |(i : ℝ) - (j : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have : |i-j| < 1 := by exact_mod_cast h
  rw [abs_lt] at this
  omega

-- An improving single swap cannot cross from one sign of bias to the other.
theorem orientation (u v : ℤ) (step : |v-u| ≤ 2) (hu : u ≠ 0)
    (improve : |u| < |v|) : (0 < u ↔ 0 < v) := by
  rw [abs_le] at step
  simp only [abs_eq_max_neg] at improve
  omega

theorem rank (u v neighbor : ℤ) (h : neighbor ≠ 0) :
    |u*neighbor| < |v*neighbor| ↔ |u| < |v| := by
  rw [abs_mul, abs_mul, mul_lt_mul_iff_left₀ (abs_pos.mpr h)]

-- Opposite signs at every contact still give all but the first unit.
theorem opposite (h : ℤ) : work h 0 true = work h (2*h) false - 1 := by
  simp [work]

def step (p q x y z : ℝ) := p*z + q*x + (1-p-q)*y

theorem monotone (p q x y z X Y Z : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : p+q ≤ 1) (hx : x ≤ X) (hy : y ≤ Y) (hz : z ≤ Z) :
    step p q x y z ≤ step p q X Y Z := by
  have hr : 0 ≤ 1-p-q := by linarith
  unfold step
  gcongr

theorem mix (p q P Q x y z t : ℝ) :
    step ((1-t)*p+t*P) ((1-t)*q+t*Q) x y z =
      (1-t)*step p q x y z + t*step P Q x y z := by
  unfold step
  ring

theorem worst (p q P Q x y z t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    min (step p q x y z) (step P Q x y z) ≤
      step ((1-t)*p+t*P) ((1-t)*q+t*Q) x y z := by
  rw [mix]
  rcases le_total (step p q x y z) (step P Q x y z) with h | h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

theorem drift (p q x y z : ℝ) :
    step p q x y z ≤ y ↔ p*(z-y) ≤ q*(y-x) := by
  unfold step
  constructor <;> intro h <;> linarith

theorem harmonic (p q x y z : ℝ) (h : p*(z-y) = q*(y-x)) :
    step p q x y z = y := by
  unfold step
  linarith


-- A centre residue and a visit number specify a contact. Each row
-- chooses a private address inside the required parity class.
def address {m a : ℕ} (f : Fin m → Fin a → Fin a) (z : Fin m × Fin a) :=
  (z.1, f z.1 z.2)

theorem no_repeat_iff {m a : ℕ} (f : Fin m → Fin a → Fin a) :
    Function.Injective (address f) ↔ ∀ i, Function.Bijective (f i) := by
  constructor
  · intro h i
    apply Finite.injective_iff_bijective.mp
    intro x y he
    exact congrArg Prod.snd (h (a₁ := (i,x)) (a₂ := (i,y)) (Prod.ext rfl he))
  · intro h x y he
    obtain ⟨i, u⟩ := x
    obtain ⟨j, v⟩ := y
    obtain rfl : i = j := congrArg Prod.fst he
    exact Prod.ext rfl ((h i).1 (congrArg Prod.snd he))

theorem path_count (m a : ℕ) :
    Fintype.card (Fin m → Equiv.Perm (Fin a)) = (Nat.factorial a)^m := by
  rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

-- Pin the first entry in the first row, leaving a permutation of its
-- remaining positions and unrestricted permutations in all other rows.
def Pinned (m a : ℕ) :=
  Equiv.Perm (Fin a) × (Fin m → Equiv.Perm (Fin (a+1)))

instance (m a : ℕ) : Fintype (Pinned m a) := by
  unfold Pinned
  infer_instance

theorem pinned_count (m a : ℕ) :
    Fintype.card (Pinned m a) = a.factorial * ((a+1).factorial)^m := by
  unfold Pinned
  rw [Fintype.card_prod, path_count, Fintype.card_perm, Fintype.card_fin]

set_option exponentiation.threshold 1700 in
theorem many_routes :
    2^1695 < Fintype.card (Pinned 25 14 × Pinned 25 10) ∧
    Fintype.card (Pinned 25 14 × Pinned 25 10) < 2^1696 := by
  rw [Fintype.card_prod, pinned_count, pinned_count]
  norm_num [Nat.factorial]


-- Environmental variation swaps two fuel packets and toggles one observed sign.
-- q is the probability of a swap, d is the baseline channel from the pilot.
theorem correction (d z : Bool) : ((d ^^ z) ^^ d) = z := by
  cases d <;> cases z <;> decide

def flipFuel {α : Type} (act : Bool) (pair : α × α) :=
  if act then pair.swap else pair

theorem restore {α : Type} (d z : Bool) (pair : α × α) :
    flipFuel ((d ^^ z) ^^ d) (flipFuel z pair) = pair := by
  cases d <;> cases z <;> simp [flipFuel]

-- a and b are probabilities of applying a compensating swap given raw
-- sign 0 or 1, independent of the baseline d. Average over a fair d.
noncomputable def rawYield (q a b : ℝ) :=
  ((1-q)*(1-a) + q*b + (1-q)*(1-b) + q*a)/2

theorem raw_loss (q a b : ℝ) :
    1-q - rawYield q a b = (1-2*q)*(a+b)/2 := by
  unfold rawYield
  ring

theorem raw_ceiling (q a b : ℝ) (hq : q ≤ 1/2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rawYield q a b ≤ 1-q := by
  have h := mul_nonneg (show 0 ≤ 1-2*q by linarith) (add_nonneg ha hb)
  linarith [raw_loss q a b]

theorem raw_direct (q : ℝ) : rawYield q 0 1 = 1/2 := by
  unfold rawYield
  ring

theorem memory_wins (q err cost : ℝ) :
    1-err-cost > rawYield q 0 0 ↔ err+cost < q := by
  unfold rawYield
  constructor <;> intro h <;> linarith

end KitRescue
