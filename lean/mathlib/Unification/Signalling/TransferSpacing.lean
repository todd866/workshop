import Unification.Signalling.TransferBank

/-! Freshness at fixed read count for a receiver with a replenished reserve. -/
namespace Unification.Signalling.TransferSpacing
open TransferBank

-- One credit per read. A burst at the first tick pays for one read
-- immediately and at most b later reads before the next burst.
theorem reserve {b k n : Nat} (x : Nat → State) (init : x 0 = ⟨0,0⟩)
    (first : Legal id b k (x 0) (x 1))
    (later : ∀ t, Legal id b 0 (x (t+1)) (x (t+2))) :
    (x (n+1)).n ≤ min k (b+1) := by
  suffices (x (n+1)).n ≤ (x (n+1)).W ∧ (x (n+1)).W ≤ min k (b+1) by omega
  induction n with
  | zero =>
    change (x 1).n ≤ (x 1).W ∧ (x 1).W ≤ min k (b+1)
    simp [Legal, init] at first
    omega
  | succ n ih =>
    change (x (n+2)).n ≤ (x (n+2)).W ∧ (x (n+2)).W ≤ min k (b+1)
    have h := later n
    simp [Legal] at h
    omega

-- f gives a nonincreasing, integer-scaled value by age.
def value (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => value f n + f n

theorem tangent (f : Nat → Nat) (dec : ∀ i j, i ≤ j → f j ≤ f i) (q g : Nat) :
    value f g + q*f q ≤ value f q + g*f q := by
  by_cases h : g ≤ q
  · suffices ∀ d, g+d ≤ q → value f g + (g+d)*f q ≤ value f (g+d) + g*f q by
      have e : g+(q-g) = q := by omega
      simpa only [e] using this (q-g) (by omega)
    intro d
    induction d with
    | zero => intro; simp
    | succ d ih =>
      intro hl
      have := ih (by omega)
      have := dec (g+d) q (by omega)
      rw [Nat.add_succ, value, Nat.succ_mul]
      omega
  · suffices ∀ d, value f (q+d) + q*f q ≤ value f q + (q+d)*f q by
      have e : q+(g-q) = g := by omega
      simpa only [e] using this (g-q)
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have := dec q (q+d) (by omega)
      rw [Nat.add_succ, value, Nat.succ_mul]
      omega

def total (f : Nat → Nat) (gaps : List Nat) := (gaps.map (value f)).sum

theorem envelope (f : Nat → Nat) (dec : ∀ i j, i ≤ j → f j ≤ f i)
    (q : Nat) (gs : List Nat) :
    total f gs + gs.length*(q*f q) ≤ gs.length*value f q + gs.sum*f q := by
  induction gs with
  | nil => simp [total]
  | cons g gs ih =>
    have := tangent f dec q g
    unfold total at *
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_mul]
    omega

theorem balanced (f : Nat → Nat)
    (q : Nat) (gs : List Nat) (h : ∀ g ∈ gs, g = q ∨ g = q+1) :
    total f gs + gs.length*(q*f q) = gs.length*value f q + gs.sum*f q := by
  induction gs with
  | nil => simp [total]
  | cons g gs ih =>
    have ih' := ih (fun k hk => h k (by simp [hk]))
    have one : value f g + q*f q = value f q + g*f q := by
      rcases h g (by simp) with e|e
      · rw [e]
      · rw [e, value, Nat.succ_mul]; omega
    unfold total at *
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_mul]
    omega

theorem optimal (f : Nat → Nat) (dec : ∀ i j, i ≤ j → f j ≤ f i)
    (q : Nat) (gs alt : List Nat) (h : ∀ g ∈ gs, g = q ∨ g = q+1)
    (count : alt.length = gs.length) (duration : alt.sum = gs.sum) :
    total f alt ≤ total f gs := by
  have up := envelope f dec q alt
  rw [count, duration] at up
  have := balanced f q gs h
  omega

-- Scaled advantage for two reads in four ticks, f(age) proportional to
-- 1, x/s, (x/s)^2. Completing the square gives the peak at half retention.
def scaled (s x a : Nat) :=
  if a = 0 then s*s else if a = 1 then x*s else x*x

theorem timingGain (s x : Nat) (h : x ≤ s) :
    total (scaled s x) [2,2] = total (scaled s x) [1,3] + x*(s-x) := by
  simp [total, scaled, value]
  have he : s = x + (s-x) := by omega
  grind

theorem peak (s x : Nat) (h : x ≤ s) :
    4*(x*(s-x)) ≤ s*s ∧ (4*(x*(s-x)) = s*s ↔ 2*x = s) := by
  have he : s = x + (s-x) := by omega
  by_cases hl : x ≤ s-x
  · have ha : s-x = x + (s-x-x) := by omega
    have eq : s*s = 4*(x*(s-x)) + (s-x-x)*(s-x-x) := by grind
    by_cases hz : s-x-x = 0
    · rw [hz, Nat.zero_mul] at eq
      omega
    · have hp := Nat.mul_pos (show 0 < s-x-x by omega) (show 0 < s-x-x by omega)
      omega
  · have ha : x = (s-x) + (x-(s-x)) := by omega
    have eq : s*s = 4*(x*(s-x)) + (x-(s-x))*(x-(s-x)) := by grind
    by_cases hz : x-(s-x) = 0
    · rw [hz, Nat.zero_mul] at eq
      omega
    · have hp := Nat.mul_pos (show 0 < x-(s-x) by omega) (show 0 < x-(s-x) by omega)
      omega

end Unification.Signalling.TransferSpacing
