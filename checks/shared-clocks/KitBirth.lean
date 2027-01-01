import KitRecharge

/-! Sign inheritance at paid births. A copy takes the current posting
sign and the private emission from the post immediately before payment.
Indices of the private train in this file start at zero. -/
namespace KitBirth

open KitRecharge

-- Prefixes consist only of reads which really occurred. No free refill.
inductive Prefix : ℕ → ℕ → ℕ → Prop
  | start : Prefix 0 2 0
  | post {k r s : ℕ} (before : Prefix k r s) (live : 0 < r) (ok : Bool) :
      Prefix (k+1) (pay r ok).1 (s+(pay r ok).2)

theorem account {k r s : ℕ} (h : Prefix k r s) :
    r ≤ 2 ∧ ∃ a : ℕ, r + s + k = 2 + 2*a := by
  induction h with
  | start => exact ⟨le_rfl, 0, rfl⟩
  | @post k r s prev live ok ih =>
    obtain ⟨hr,a,ha⟩ := ih
    obtain ⟨ht,hb⟩ := stock_balance r ok live hr
    exact ⟨hb, a + (if ok then 1 else 0), by cases ok <;> simp at ht ⊢ <;> omega⟩

theorem payout_full {r : ℕ} (hr : r ≤ 2) (ok : Bool) (h : (pay r ok).2 = 1) :
    (pay r ok).1 = 2 := by
  interval_cases r <;> cases ok <;> simp [pay] at *

def sign (p : Bool) (k : ℕ) : Bool := p ^^ (k % 2 == 1)

theorem paid_phase {k s : ℕ} (h : Prefix k 2 s) (p : Bool) :
    sign p (k+2) = sign p s := by
  obtain ⟨_,a,ha⟩ := account h
  unfold sign
  rw [show (k+2)%2 = s%2 by omega]

theorem even_price (p : Bool) (j : ℕ) : sign p (10*j) = p := by
  unfold sign
  rw [show 10*j%2 = 0 by omega]
  simp

theorem odd_price (p : Bool) (j : ℕ) :
    sign p (9*j) ≠ sign p (9*(j+1)) := by
  unfold sign
  cases p <;> simp <;> omega

theorem wait_control (p : Bool) (j : ℕ) :
    sign p (9*j+1) = sign p (9*(j+1)) := by
  unfold sign
  rw [show (9*j+1)%2 = 9*(j+1)%2 by omega]

-- All receivers keep their own posting sign. The same label works
-- across an arbitrary set of links when the inherited sender bit agrees.
theorem heights (p r : Bool) :
    KitRelay.q p r r = -KitRelay.bit (p ^^ r) := by decide +revert

theorem own_slip (p r p' r' : Bool) :
    slip (site p r (false,true)) (site p' r' (false,true)) ≠ 0 ↔
      p ≠ p' ∧ r ≠ r' := by decide +revert

-- One possible family of private motion. No phase is prescribed.
abbrev Train := ℕ → Bool
def motif (i : ℕ) : Bool := (180 / 2^(i%8)) % 2 == 1

def segment (x : Train) (i len : ℕ) : Prop :=
  ∃ a : Fin 8, ∀ t < len, x (i+t) = motif (a.val+t)

def admissible (x : Train) : Prop :=
  ∃ cut : ℕ, ∀ i len : ℕ, i + len ≤ 110 →
    (i + len ≤ cut ∨ cut ≤ i) → segment x i len

def hit (x : Train) (i : ℕ) := x i == x (i+2)

theorem template_stop (a : Fin 8) :
    ∃ t : Fin 4, motif (a.val+t.val) ≠ motif (a.val+(t.val+2)) ∧
      motif (a.val+(t.val+1)) ≠ motif (a.val+(t.val+3)) := by decide +revert

theorem template_pair (a : Fin 8) :
    motif (a.val+0) ≠ motif (a.val+9) ∨
    motif (a.val+18) ≠ motif (a.val+27) := by decide +revert

theorem two_losses (x : Train) (hx : admissible x) :
    ∃ t : ℕ, t ≤ 11 ∧ hit x t = false ∧ hit x (t+1) = false := by
  obtain ⟨cut,h⟩ := hx
  have hs : ∃ i : ℕ, i ≤ 7 ∧ segment x i 7 := by
    by_cases hc : cut ≤ 7
    · exact ⟨7, le_rfl, h 7 7 (by decide) (.inr hc)⟩
    exact ⟨0, by decide, h 0 7 (by decide) (.inl (by omega))⟩
  obtain ⟨i,hi,a,ha⟩ := hs
  obtain ⟨t,h1,h2⟩ := template_stop a
  refine ⟨i+t.val, by omega, ?_, ?_⟩
  · simp only [hit, Nat.add_assoc, beq_eq_false_iff_ne]
    rw [ha _ (by omega), ha _ (by omega)]
    exact h1
  · simp only [hit, Nat.add_assoc, beq_eq_false_iff_ne]
    rw [ha _ (by omega), ha _ (by omega)]
    exact h2

-- Each nonzero term is one pair of cheap copies with different
-- receiver signs. Two consecutive pairs use 28 waveform entries.
def bad (x : Train) (i : ℕ) := if x i == x (i+9) then 0 else 1
def block (x : Train) (i : ℕ) := bad x i + bad x (i+18)
def exposedPairs (x : Train) := block x 10 + block x 46 + block x 82

theorem block_positive (x : Train) (i : ℕ) (h : segment x i 28) :
    1 ≤ block x i := by
  obtain ⟨a,ha⟩ := h
  have hh := template_pair a
  unfold block bad
  simp only [Nat.add_assoc]
  have e := ha 0 (by decide)
  rw [Nat.add_zero i] at e
  rw [e, ha 9 (by decide), ha 18 (by decide), ha 27 (by decide)]
  split <;> split <;> simp_all

theorem two_exposed (x : Train) (hx : admissible x) : 2 ≤ exposedPairs x := by
  obtain ⟨cut,h⟩ := hx
  have good (i : ℕ) (hi : i+28 ≤ 110) (hs : i+28 ≤ cut ∨ cut ≤ i) :
      1 ≤ block x i := block_positive x i (h i 28 hi hs)
  unfold exposedPairs
  by_cases h1 : cut ≤ 38
  · have := good 46 (by decide) (by omega)
    have := good 82 (by decide) (by omega)
    omega
  by_cases h2 : cut ≤ 74
  · have := good 10 (by decide) (by omega)
    have := good 82 (by decide) (by omega)
    omega
  have := good 10 (by decide) (by omega)
  have := good 46 (by decide) (by omega)
  omega

-- The offspring that advances is uniform even though the reserve
-- is chosen first. The bad-event lower bound after a cheap win is 1/3.
theorem bid_mass (b c : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    (1:ℚ)/3 ≤ (b+c:ℚ)/12 := by
  have : (4:ℚ) ≤ (b:ℚ)+c := by exact_mod_cast (show 4 ≤ b+c by omega)
  linarith

theorem front_weights (z : ℚ) (hz : 1/3 ≤ z) :
    (11:ℚ)/20*(1-z) ≤ 22/60 ∧
    (27:ℚ)/60 = 9/(9+11) := by constructor <;> linarith

-- A comparison decision may count an advance followed by the forced
-- retreat of a failed daughter as a hold. At one patch extinction is
-- immediate, so no such correction is available.
def oddsDown (i : ℕ) : ℚ := if i = 1 then 33/60 else 22/60
def blend (u d x y z : ℚ) := u*z + d*x + (1-u-d)*y
def step (f : ℕ → ℚ) (i : ℕ) :=
  if i = 0 then 0 else if 64 ≤ i then 1
  else blend (27/60) (oddsDown i) (f (i-1)) (f i) (f (i+1))

def lower : ℕ → ℕ → ℚ
  | 0 => fun i => if 64 ≤ i then 1 else 0
  | n+1 => step (lower n)

theorem weights (i : ℕ) : 0 ≤ oddsDown i ∧ oddsDown i ≤ 33/60 := by
  unfold oddsDown
  split <;> norm_num

theorem local_bounds (f : ℕ → ℚ) (hf : Monotone f) (i : ℕ)
    (lo : 0 < i) (hi : i < 64) :
    (27/60)*f i + (33/60)*f (i-1) ≤ step f i ∧
    step f i ≤ (27/60)*f (i+1) + (33/60)*f i := by
  rw [step, ite_eq_right (by omega), ite_eq_right (by omega), blend]
  have ha := hf (show i-1 ≤ i by omega)
  have hb := hf (show i ≤ i+1 by omega)
  obtain ⟨hd,hu⟩ := weights i
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ha)]
  · linarith [mul_nonneg hd (sub_nonneg.mpr ha)]

theorem step_order (f : ℕ → ℚ) (hf : Monotone f) (hl : f 0 = 0) (hh : f 64 = 1) :
    Monotone (step f) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h0 : i = 0
  · subst i
    have h := (local_bounds f hf 1 (by decide) (by decide)).1
    have he : step f 0 = 0 := by simp [step]
    rw [he]
    linarith [hf (show 0 ≤ (1:ℕ) by decide), hf (show 0 ≤ (1:ℕ)-1 by decide)]
  by_cases h1 : 64 ≤ i
  · simp [step, h1, show 64 ≤ i+1 by omega, h0]
  have hu := (local_bounds f hf i (by omega) (by omega)).2
  by_cases h2 : 64 ≤ i+1
  · rw [show step f (i+1) = 1 by simp [step, h2]]
    linarith [hf (show i ≤ 64 by omega), hf (show i+1 ≤ 64 by omega)]
  have hv := (local_bounds f hf (i+1) (by omega) (by omega)).1
  exact hu.trans (by simpa only [Nat.add_sub_cancel] using hv)

theorem lower_order (n : ℕ) :
    Monotone (lower n) ∧ lower n 0 = 0 ∧ lower n 64 = 1 := by
  induction n with
  | zero =>
    refine ⟨?_, by simp [lower], by simp [lower]⟩
    intro i j h
    simp only [lower]
    split <;> split <;> first | norm_num; done | omega
  | succ n ih =>
    rw [lower]
    exact ⟨step_order _ ih.1 ih.2.1 ih.2.2, by simp [step], by simp [step]⟩

-- A history-dependent chance of a bad daughter is allowed. Each
-- conditional successor value must dominate the corresponding lower
-- value. No independence between different contests is required.
theorem conditional_step (n i : ℕ) (lo : 0 < i) (hi : i < 64)
    (u d x y z : ℚ) (hu : 27/60 ≤ u) (hd : 0 ≤ d) (hd' : d ≤ oddsDown i)
    (valid : u+d ≤ 1)
    (hx : lower n (i-1) ≤ x) (hy : lower n i ≤ y) (hz : lower n (i+1) ≤ z) :
    lower (n+1) i ≤ blend u d x y z := by
  rw [lower, step, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hf := (lower_order n).1
  have a := mul_nonneg (sub_nonneg.mpr hu)
    (sub_nonneg.mpr (hf (show i ≤ i+1 by omega)))
  have b := mul_nonneg (sub_nonneg.mpr hd')
    (sub_nonneg.mpr (hf (show i-1 ≤ i by omega)))
  unfold blend
  linarith [mul_le_mul_of_nonneg_left hx hd,
    mul_le_mul_of_nonneg_left hy (show 0 ≤ 1-u-d by linarith),
    mul_le_mul_of_nonneg_left hz (show 0 ≤ u by linarith)]

-- A growth control. If a free delay makes every cheap sibling pair
-- safe, the expensive family faces an adverse homogeneous walk.
theorem free_delay_odds :
    (2:ℚ)*9^63/(11^64-9^64) < 1/1000000 := by norm_num

end KitBirth
