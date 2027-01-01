import Mathlib

/-! Gluing the local counts of clock domains. A connector can invert the names of
the two signs. Sender twins share a sign but keep distinct fuel-bank offsets. -/
namespace KitRelay

structure Site where
  p : Bool
  r : Bool
  c : Bool

def bit (b : Bool) : ℤ := if b then 1 else 0

def q (p r c : Bool) : ℤ := (1 - 2 * bit c) * (bit r - bit p)

def jump (a b : Site) (e : Bool) : ℤ :=
  q (a.p ^^ e) b.r b.c - q b.p b.r b.c

def agrees (a b : Site) (e : Bool) : Prop :=
  (a.c ^^ e) = b.c ∨ (a.p ^^ e) = b.p

theorem queue_range (p r c : Bool) : -1 ≤ q p r c ∧ q p r c ≤ 1 := by
  decide +revert

theorem one_direction (p p' r c : Bool) : q p r c = 1 → q p' r c ≠ -1 := by
  decide +revert

theorem join_test (a b : Site) (e : Bool) :
    jump a b e + jump b a e = 0 ↔ agrees a b e := by
  cases a
  cases b
  unfold agrees
  decide +revert

theorem parity (a b : Site) (e : Bool) :
    (jump a b e - bit b.p + bit a.p - bit e) % 2 = 0 := by
  cases a
  cases b
  decide +revert

abbrev Path := List (Bool × Site)

-- The receiver height at a is the sender height h plus q a.p a.r a.c.
-- Both cross-links on each edge must fit these same receiver heights.
def fits (a : Site) (h : ℤ) : Path → Prop
  | [] => True
  | (e,b) :: rest => ∃ k : ℤ, k - h = jump a b e ∧
      h - k = jump b a e ∧ fits b k rest

def compatible (a : Site) : Path → Prop
  | [] => True
  | (e,b) :: rest => agrees a b e ∧ compatible b rest

theorem path_iff (a : Site) (h : ℤ) (l : Path) :
    fits a h l ↔ compatible a l := by
  induction l generalizing a h with
  | nil => simp [fits, compatible]
  | cons hd rest ih =>
    obtain ⟨e,b⟩ := hd
    rw [fits, compatible, ← join_test]
    constructor
    · rintro ⟨k,hk,hk',tail⟩
      exact ⟨by omega, (ih b k).mp tail⟩
    · rintro ⟨eq,tail⟩
      exact ⟨h + jump a b e, by omega, by omega, (ih _ _).mpr tail⟩

def advance (a : Site) : Path → ℤ
  | [] => 0
  | (e,b) :: rest => jump a b e + advance b rest

def flips : Path → ℤ
  | [] => 0
  | (e,_) :: rest => bit e + flips rest

def lastSign (a : Site) : Path → Bool
  | [] => a.p
  | (_,b) :: rest => lastSign b rest

theorem path_parity (a : Site) (l : Path) :
    (advance a l - bit (lastSign a l) + bit a.p - flips l) % 2 = 0 := by
  induction l generalizing a with
  | nil => simp [advance, lastSign, flips]
  | cons hd rest ih =>
    obtain ⟨e,b⟩ := hd
    rw [advance, lastSign, flips]
    have := parity a b e
    specialize ih b
    omega

theorem odd_loop (a : Site) (l : Path) (back : lastSign a l = a.p)
    (odd : flips l % 2 = 1) : advance a l ≠ 0 := by
  have hp := path_parity a l
  rw [back] at hp
  omega

-- A uniform sender/receiver base of four posts has been completed.
-- The long side may now make a fifth post. The opposite side has no stock.
def extra (senderLong : Bool) (own other : ℤ) : Bool :=
  if senderLong then decide (own ≤ 0 ∧ other ≤ 0)
  else decide (own ≥ 0 ∧ other ≥ 0)

def pays (senderLong : Bool) (own other : ℤ) : Bool :=
  extra senderLong own other && decide (own ≠ 0)

def visits (s : Bool) (v w : ℤ) : ℤ :=
  bit (decide (v = 0)) +
  min (4 + bit (s && extra s v w) + bit (decide (v = 1)))
      (4 + bit (!s && extra s v w) + bit (decide (v = -1)))

theorem shelf (s : Bool) (v w : ℤ) (hv : -1 ≤ v ∧ v ≤ 1) (hw : -1 ≤ w ∧ w ≤ 1) :
    visits s v w = 4 + bit (decide (v = 0)) + bit (pays s v w) := by
  obtain ⟨_, _⟩ := hv
  obtain ⟨_, _⟩ := hw
  interval_cases v <;> interval_cases w <;> cases s <;> decide

def twice (f : Bool → ℤ) := f false + f true

-- p and r are expressed in the destination receiver's alphabet, so the
-- other receiver's convention d has already been transported across the link.
def totalVisits (s c d : Bool) : ℤ :=
  twice fun p => twice fun r => twice fun t =>
    visits s (q p r c) (if s then q p t d else q t r c)

theorem visits_table (s c d : Bool) :
    totalVisits s c d = 37 + bit (!s || (c == d)) := by decide +revert

-- Active port (false or true), and the residue at which it defers.
abbrev Code := Bool × Bool

def leading (v : Code) (z coin : Bool) : Bool :=
  if z == v.2 then !v.1 else coin

def guess (u : Code) (first : Bool) : Bool :=
  if first == u.1 then !u.2 else u.2

def correct (u v : Code) (x y coin : Bool) : ℤ :=
  let first := leading v (if v.1 then y else x) coin
  let a := if u.1 then false else guess u first
  let b := if u.1 then guess u first else false
  bit (a == x) + bit (b == y)

def bothDraws (u v : Code) : ℤ :=
  8 * twice (fun x => twice fun y => twice fun z => correct u v x y z)

def agreement (u v : Code) : ℤ :=
  if u.1 != v.1 then 0 else if u.2 == v.2 then 1 else -1

theorem order_table (u v : Code) : bothDraws u v = 64 + 16 * agreement u v := by
  decide +revert

def meanFuel (s c d : Bool) (u v : Code) : ℤ :=
  32 * totalVisits s c d + bothDraws u u + bothDraws u v

theorem fuel_table (s c d : Bool) (u v : Code) :
    meanFuel s c d u v =
      1328 + 32 * bit (!s || (c == d)) + 16 * agreement u v := by
  rw [meanFuel, visits_table, order_table, order_table]
  have self : agreement u u = 1 := by decide +revert
  rw [self]
  ring

theorem fuel_symmetry (s c d : Bool) (u v : Code) :
    meanFuel s c d u v = meanFuel s d c v u := by
  rw [fuel_table, fuel_table]
  decide +revert

theorem optimal (s c d : Bool) (u v : Code) :
    meanFuel s c d u v ≤ 1376 ∧
    (meanFuel s c d u v = 1376 ↔ (s = false ∨ c = d) ∧ u = v) := by
  rw [fuel_table]
  decide +revert

-- Multiplying a local contest by the factors unchanged outside the
-- focal district gives the edge-by-edge stationary balance equation.
theorem balance (x y rest f g : ℚ) (n : ℕ) (ratio : x^n*f = y^n*g) :
    (rest*x)^n*f = (rest*y)^n*g := by
  rw [mul_pow, mul_pow, mul_assoc, mul_assoc, ratio]

-- Divide every edge weight by 86^n. G is the compatible mass,
-- B is the incompatible mass and U is the mass for the same code.
noncomputable def G (n : ℕ) : ℝ := 1 + 2*(85/86:ℝ)^n + (84/86:ℝ)^n
noncomputable def B (n : ℕ) : ℝ := (84/86:ℝ)^n + 2*(83/86:ℝ)^n + (82/86:ℝ)^n
noncomputable def U (n : ℕ) : ℝ := 1 + (84/86:ℝ)^n

noncomputable def clockProb (n : ℕ) := G n / (G n + B n)
noncomputable def codeProb (n : ℕ) := U n / (G n + B n)

theorem edge_bounds (n : ℕ) :
    clockProb n ∈ Set.Icc (0:ℝ) 1 ∧ codeProb n ∈ Set.Icc (0:ℝ) 1 ∧
    1 - clockProb n ≤ 4*(84/86:ℝ)^n ∧ (85/86:ℝ)^n ≤ 4*(1 - codeProb n) := by
  have hg : 1 ≤ G n := by
    unfold G
    have : 0 ≤ 2*(85/86:ℝ)^n + (84/86:ℝ)^n := by positivity
    linarith
  have hb : 0 ≤ B n := by unfold B; positivity
  have hu : U n + 2*(85/86:ℝ)^n = G n := by unfold G U; ring
  have hn : 0 ≤ U n := by unfold U; positivity
  have hp : 0 ≤ (85/86:ℝ)^n := by positivity
  have h : 0 < G n + B n := by linarith
  have hB : B n ≤ 4*(84/86:ℝ)^n := by
    unfold B
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 83/86)
      (by norm_num : (83/86:ℝ) ≤ 84/86) n,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 82/86)
      (by norm_num : (82/86:ℝ) ≤ 84/86) n]
  have hS : G n + B n ≤ 8 := by
    unfold G
    linarith [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 85/86) (by norm_num) (n := n),
      pow_le_one₀ (by norm_num : (0:ℝ) ≤ 84/86) (by norm_num) (n := n)]
  unfold clockProb codeProb
  refine ⟨⟨div_nonneg (by linarith) h.le, (div_le_one h).mpr (by linarith)⟩,
    ⟨div_nonneg hn h.le, (div_le_one h).mpr (by linarith)⟩, ?_, ?_⟩
  · rw [sub_le_comm, le_div_iff₀ h]
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ G n + B n by linarith)
      (by positivity : 0 ≤ 4*(84/86:ℝ)^n)
    linarith
  · have hm := mul_le_mul_of_nonneg_left hS hp
    have hl : U n / (G n + B n) ≤ 1 - (85/86:ℝ)^n/4 := by
      rw [div_le_iff₀ h]
      linarith
    linarith

theorem power_sandwich (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    1-x^m ≤ (m:ℝ)*(1-x) ∧ (m:ℝ)*(1-x)*x^m ≤ 1-x^m := by
  obtain ⟨h0,h1⟩ := hx
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1 (n := m+1)) (sub_nonneg.mpr h1)
    rw [pow_succ] at hm
    rw [pow_succ, Nat.cast_succ]
    constructor
    · linarith [mul_le_mul_of_nonneg_left ih.1 h0,
        mul_le_mul_of_nonneg_left h1 (show 0 ≤ (m:ℝ)*(1-x) from
          mul_nonneg (by positivity) (sub_nonneg.mpr h1))]
    · linarith [mul_le_mul_of_nonneg_left ih.2 h0]

-- With 2^k edges and 1+40k copies per district the two probabilities
-- separate. The edge-product law is derived in KIT_RELAY.md.
theorem separation (k : ℕ) :
    1 - clockProb (40*k)^(2^k) ≤ 4*(4/5:ℝ)^k ∧
    codeProb (40*k)^(2^k) ≤ 4*(4/5:ℝ)^k := by
  obtain ⟨hc,hu,hc',hu'⟩ := edge_bounds (40*k)
  constructor
  · have hb := (power_sandwich _ hc (2^k)).1.trans
      (mul_le_mul_of_nonneg_left hc' (by positivity))
    refine hb.trans ?_
    push_cast
    rw [pow_mul, mul_left_comm, ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by norm_num)
  · have hb := (power_sandwich _ hu (2^k)).2
    have hp : 0 ≤ codeProb (40*k)^(2^k) := pow_nonneg hu.1 _
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu' (by positivity : (0:ℝ) ≤ ↑(2^k:ℕ))) hp
    push_cast at hb hm
    have hpow : (5/4:ℝ)^k ≤ (2:ℝ)^k*(85/86:ℝ)^(40*k) := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have bound : (5/4:ℝ)^k*codeProb (40*k)^(2^k) ≤ 4 := by
      linarith [mul_le_mul_of_nonneg_right hpow hp]
    rw [show (4/5:ℝ) = (5/4:ℝ)⁻¹ by norm_num, inv_pow, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), mul_comm]
    exact bound

-- b j is the chance of a bad adapter after j local proposals.
-- The favourable fixation probability p is at least 1/43. Reverse
-- fixation q is at most p times the residual error e.
theorem repair (b : ℕ → ℝ) (p q e : ℝ)
    (start : b 0 ≤ 1) (he : 0 ≤ e) (hp : 1/43 ≤ p)
    (hq : 0 ≤ q) (odds : q ≤ p * e) (stay : p + q ≤ 1)
    (step : ∀ j, b (j+1) = (1-p-q)*b j + q) (k : ℕ) :
    b k ≤ e + (42/43:ℝ)^k := by
  induction k with
  | zero => rw [pow_zero]; linarith
  | succ j ih =>
    rw [step, pow_succ]
    have hu := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1-p-q by linarith)
    have hv := mul_le_mul_of_nonneg_right (show 1-p-q ≤ 42/43 by linarith)
      (by positivity : 0 ≤ (42/43:ℝ)^j)
    linarith [mul_nonneg hq he]

private theorem scale_pair (x y z : ℝ) (hx : x ≤ z) (hy : y ≤ z)
    (bound : 64 * (z + z) < 1/1250) : 64 * (x + y) < 1/1250 := by
  linarith

theorem repair_union (m k : ℕ) (hm : 510 ≤ m) (hk : 510 ≤ k) :
    64 * ((42/43:ℝ)^m + (42/43:ℝ)^k) < 1/1250 := by
  have h : (42/43:ℝ)^510 ≤ (603/2000:ℝ)^10 := by
    rw [show 510 = 51 * 10 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 42/43)
    (by norm_num) hm
  have hq := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 42/43)
    (by norm_num) hk
  have bound : 64 * ((603/2000:ℝ)^10 + (603/2000:ℝ)^10) < 1/1250 := by norm_num
  exact scale_pair _ _ _ (hp.trans h) (hq.trans h) bound

end KitRelay
