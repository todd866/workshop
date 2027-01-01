import Mathlib

namespace KitInvasion

noncomputable section

-- A local insertion displaces one bit and keeps a record. With a
-- prepared zero the first output is a faithful copy of the parent.
theorem insertion (a b c z : Bool) :
    (a ^^ (a ^^ z), b, c) = (z,b,c) ∧ (a ^^ false) = a := by decide +revert

-- Raffle on realised work. One ticket is a sixteenth of a unit.
theorem tickets (pairs swaps moved : ℤ) (hp : 0 ≤ pairs ∧ pairs ≤ 20)
    (hs : 0 ≤ swaps ∧ swaps ≤ 2*pairs) (hm : 0 ≤ moved ∧ moved ≤ 1) :
    0 ≤ 4 + 8*pairs - swaps - 4*moved ∧
    4 + 8*pairs - swaps - 4*moved ≤ 164 := by omega

theorem ticket_mean (a b c d x : ℝ) :
    32768 * (1/4 + 7/8 + ((a+b+c+d)/2048)/16 - x/16) =
    36864 + a+b+c+d-2048*x := by ring

-- Four consecutive carriers play one physical window. Values below
-- are taken from the independent finite enumeration in kit_invasion.py.
def g0 (t : ℝ) := 9968 + (5152-9968)*t
def g1 (t : ℝ) := 10014 + (5200-10014)*t
def g2 (t : ℝ) := 10340 + (5528-10340)*t
def gOpp (t : ℝ) := 9948 + (5248-9948)*t
def g3 (t : ℝ) := 10556 + (5856-10556)*t
def g4 (t : ℝ) := 10944 + (6464-10944)*t

def outerC (t : ℝ) := 36864 + g1 t + g2 t + g3 t + g4 t - 2048
def innerC (t : ℝ) := 36864 + g2 t + g3 t + 2*g4 t - 2048
def outerD (t : ℝ) := 36864 + g0 t + g1 t + g2 t + g3 t
def innerD (t : ℝ) := 36864 + 2*g0 t + g1 t + g2 t
def up (t : ℝ) := outerC t + innerC t
def down (t : ℝ) := outerD t + innerD t

theorem nearest (t : ℝ) (ht : t ≤ 1) : outerC t < outerD t := by
  unfold outerC outerD g0 g1 g2 g3 g4
  linarith

theorem lone (t : ℝ) (ht : t ≤ 1) :
    36864 + 4*g1 t - 2048 < 36864 + 2*g1 t + 2*g0 t := by
  unfold g0 g1
  linarith

theorem interface (t : ℝ) : up t - down t = 1122*t - 626 := by
  unfold up down outerC outerD innerC innerD g0 g1 g2 g3 g4
  ring

theorem interior (t : ℝ) : down t < up t ↔ 313/561 < t := by
  constructor <;> intro h <;> linarith [interface t]

theorem rates (t : ℝ) (ht' : t ≤ 1) :
    0 < up t ∧ 0 < down t := by
  unfold up down innerC innerD outerC outerD g0 g1 g2 g3 g4
  constructor <;> linarith

-- Expected marginal from the same windows after random mixing.
def marginal (t f : ℝ) :=
  (g1 t - g0 t)*(1-f)^3 +
  (2*(g2 t - g1 t)+(gOpp t - g1 t))*f*(1-f)^2 +
  (2*(g3 t - g2 t)+(g3 t - gOpp t))*f^2*(1-f) +
  (g4 t - g3 t)*f^3

theorem mixed_bound (t f : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hf : 0 ≤ f) (hf' : f ≤ 1) : marginal t f ≤ 388+220*t := by
  have e : 388+220*t - marginal t f =
      (1-f)*((1-t)*(342-106*f-112*f^2) + t*560) := by
    unfold marginal g0 g1 g2 gOpp g3 g4
    ring
  have a : 0 ≤ 342-106*f-112*f^2 := by nlinarith
  have h := mul_nonneg (sub_nonneg.mpr hf')
    (add_nonneg (mul_nonneg (sub_nonneg.mpr ht') a) (mul_nonneg ht (by norm_num : (0:ℝ) ≤ 560)))
  linarith

theorem different_signs (t f : ℝ) (ht : 313/561 < t) (ht' : t < 31/55)
    (hf : 0 ≤ f) (hf' : f ≤ 1) : down t < up t ∧ marginal t f / 8192 < 1/16 := by
  exact ⟨(interior t).mpr ht, by
    have e := mixed_bound t f (by linarith) (by linarith) hf hf'
    linarith⟩

-- h(i) satisfies a ballot equation. Consecutive differences are
-- multiplied by the loss/gain ratio even in the presence of idle draws.
theorem harmonic (a b c u d : ℝ) (hu : 0 < u)
    (h : b = u*c + d*a + (1-u-d)*b) : c-b = d/u*(b-a) := by
  field_simp
  linarith

def chain : List ℝ → ℝ → ℝ → ℝ → Prop
  | [], _, y, z => y = z
  | r :: rs, x, y, z => ∃ w, w-y = r*(y-x) ∧ chain rs y w z

def scale : List ℝ → ℝ
  | [] => 1
  | r :: rs => 1 + r * scale rs

theorem telescope {rs : List ℝ} {x y z : ℝ} (h : chain rs x y z) :
    z-x = (y-x)*scale rs := by
  induction rs generalizing x y with
  | nil =>
    change y = z at h
    simp [scale, h]
  | cons r tail ih =>
    obtain ⟨w, hw, sub⟩ := h
    have hs := ih sub
    rw [hw] at hs
    rw [scale]
    linarith

theorem single_seed {rs : List ℝ} {p : ℝ} (h : chain rs 0 p 1) :
    p = 1/scale rs := by
  have eq := telescope h
  simp only [sub_zero] at eq
  have hn : scale rs ≠ 0 := by intro bad; rw [bad, mul_zero] at eq; norm_num at eq
  exact (eq_div_iff hn).mpr eq.symm

theorem scale_append (x y : List ℝ) :
    scale (x ++ y) = scale x + x.prod*(scale y-1) := by
  induction x with
  | nil => simp [scale]
  | cons a t ih =>
    rw [List.cons_append, scale, ih, scale, List.prod_cons]
    ring

theorem geometric (k : ℕ) (r : ℝ) :
    (1-r)*scale (List.replicate k r) = 1-r^(k+1) := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    rw [List.replicate_succ, scale, pow_succ r (k+1)]
    linear_combination r*ih

theorem neutral (x y : List ℝ) (k : ℕ) :
    scale (x ++ (List.replicate k 1 ++ y)) =
    scale x + x.prod*((k : ℝ) + scale y - 1) := by
  have h : scale (List.replicate k 1 ++ y) = (k:ℝ) + scale y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, scale, ih]
      push_cast
      ring
  rw [scale_append, h]

theorem fixed_tails (x y : List ℝ) (k : ℕ) (r : ℝ) (hr : r ≠ 1) :
    scale (x ++ (List.replicate k r ++ y)) =
      scale x + x.prod*(r/(1-r) + r^k*(scale y-1-r/(1-r))) := by
  rw [scale_append, scale_append, List.prod_replicate]
  have h := geometric k r
  rw [pow_succ] at h
  have hn : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  field_simp
  linear_combination x.prod*h

open Filter in
theorem positive_limit (x y : List ℝ) (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hx : 0 < scale x) (hp : 0 < x.prod) :
    Tendsto (fun k => 1/scale (x ++ (List.replicate k r ++ y))) atTop
      (nhds (1/(scale x+x.prod*(r/(1-r))))) ∧
    0 < 1/(scale x+x.prod*(r/(1-r))) := by
  have hpos : 0 < scale x+x.prod*(r/(1-r)) :=
    add_pos hx (mul_pos hp (div_pos hr (sub_pos.mpr hr')))
  refine ⟨?_, by positivity⟩
  have h := (((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').mul_const
    (scale y-1-r/(1-r))).const_add (r/(1-r))).const_mul x.prod
  have hc := h.const_add (scale x)
  simp only [zero_mul, add_zero] at hc
  simp_rw [fixed_tails x y _ r hr'.ne]
  exact tendsto_const_nhds.div hc hpos.ne'

theorem scale_ge_one (rs : List ℝ) (h : ∀ t ∈ rs, 0 < t) : 1 ≤ scale rs := by
  induction rs with
  | nil => simp [scale]
  | cons t l ih =>
    simp only [List.forall_mem_cons] at h
    rw [scale]
    linarith [mul_nonneg h.1.le (show 0 ≤ scale l by linarith [ih h.2])]

theorem scale_ge_prod (x : List ℝ) (hx : ∀ t ∈ x, 0 < t) : x.prod ≤ scale x := by
  induction x with
  | nil => simp [scale]
  | cons t l ih =>
    simp only [List.forall_mem_cons] at hx
    rw [List.prod_cons, scale]
    linarith [mul_le_mul_of_nonneg_left (ih hx.2) hx.1.le]

theorem rare_bound (x y : List ℝ) (k : ℕ) (r : ℝ) (hr : 1 < r)
    (hx : ∀ t ∈ x, 0 < t) (hy : ∀ t ∈ y, 0 < t) :
    1/scale (x ++ (List.replicate k r ++ y)) ≤ (1/r)^k / x.prod := by
  have hpos : 0 < r := by linarith
  have hp : 0 < x.prod := List.prod_pos hx
  have hb : r^k ≤ scale (List.replicate k r ++ y) := by
    induction k with
    | zero => simpa using scale_ge_one y hy
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, scale, pow_succ]
      linarith [mul_le_mul_of_nonneg_left ih hpos.le]
  have h : r^k*x.prod ≤ scale (x ++ (List.replicate k r ++ y)) := by
    rw [scale_append]
    linarith [scale_ge_prod x hx, mul_le_mul_of_nonneg_left hb hp.le]
  have eq : (1/r)^k / x.prod = 1/(r^k*x.prod) := by
    rw [div_pow, one_pow]
    field_simp
  rw [eq]
  exact one_div_le_one_div_of_le (by positivity) h

-- The incoming alternating sign acts on a private circle by a reflection
-- on one stroke and the identity on the other. A receiver can apply a
-- fixed isometry before each arrival, or pre-compensate from its last bit.
def kick {A : Type*} [AddCommGroup A] (x : Bool) (q : A) := if x then -q else q

def stroke {A : Type*} [AddCommGroup A] (v : A) (x c : Bool) (b q : A) :=
  v + kick x (kick c q + b)

theorem fixed_four {A : Type*} [AddCommGroup A] (v : A) (x c : Bool) (b q : A) :
    stroke v (!x) c b (stroke v x c b (stroke v (!x) c b (stroke v x c b q))) = q := by
  cases x <;> cases c <;> simp [stroke, kick] <;> abel

theorem predict_next {A : Type*} [AddCommGroup A] (v : A) (last : Bool) (q : A) :
    stroke v (!last) (!last) 0 q = v + q := by
  cases last <;> simp [stroke, kick]

theorem wrong_next {A : Type*} [AddCommGroup A] (v : A) (last : Bool) (q : A) :
    stroke v (!last) last 0 q = v - q := by
  cases last <;> simp [stroke, kick, sub_eq_add_neg]

theorem undo_stroke {A : Type*} [AddCommGroup A] (v : A) (x c : Bool) (b q : A) :
    kick c (kick x (stroke v x c b q - v) - b) = q := by
  cases x <;> cases c <;> simp [stroke, kick]

-- A blind four-command tape may change the reflection choice each time.
-- Complementary incoming phases complement all four mismatch bits.
def pilot {A : Type*} [AddCommGroup A] (v : A) (mismatch : Bool) (q : A) :=
  v + kick mismatch q

theorem mismatch {A : Type*} [AddCommGroup A] (v : A) (x c : Bool) (q : A) :
    stroke v x c 0 q = pilot v (x ^^ c) q := by
  cases x <;> cases c <;> simp [stroke, pilot, kick]

def repeats {A : Type*} [AddCommGroup A] (v q : A) (a b c d : Bool) : Prop :=
  let q₁ := pilot v a q
  let q₂ := pilot v b q₁
  let q₃ := pilot v c q₂
  let q₄ := pilot v d q₃
  q₂ = q ∨ q₃ = q₁ ∨ q₄ = q₂ ∨ q₄ = q

theorem blind_pair {A : Type*} [AddCommGroup A] (v q p : A) (a b c d : Bool) :
    repeats v q a b c d ∨ repeats v p (!a) (!b) (!c) (!d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [repeats, pilot, kick]

theorem fuel_margin (paid : ℝ) (hp : paid < 1/2) (a b : ℕ) (ha : a ≤ 5) (hb : b ≤ 5)
    (loss : a ≤ 4 ∨ b ≤ 4) : ((a : ℝ)+b)/2 < 5-paid := by
  have h : a+b ≤ 9 := by omega
  have : (a:ℝ)+b ≤ 9 := by exact_mod_cast h
  linarith

theorem free_distinct (M q i j : ℕ) (hi : i < M) (hj : j < M)
    (h : (i + q) % M = (j + q) % M) : i = j := by
  have he : Nat.ModEq M (i+q) (j+q) := h
  have hf : i % M = j % M := Nat.ModEq.add_right_cancel' q he
  simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hf

-- After receiving a fallible initial cue, no further observations.
theorem noisy_bound (p : ℝ) (hp : 1/2 ≤ p) (hp' : p ≤ 1)
    (a b : ℕ) (ha : a ≤ 5) (hb : b ≤ 5) (loss : a ≤ 4 ∨ b ≤ 4) :
    p*a + (1-p)*b ≤ 4+p := by
  have h : a+b ≤ 9 := by omega
  have hs : (a:ℝ)+b ≤ 9 := by exact_mod_cast h
  have hs' : (a:ℝ) ≤ 5 := by exact_mod_cast ha
  linarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hp'),
    mul_le_mul_of_nonneg_left hs' (show 0 ≤ 2*p-1 by linarith)]

theorem cue_values (p cost : ℝ) :
    (p*5 + (1-p)*4 - cost > 9/2 ↔ p > 1/2+cost) ∧
    (p*5 + (1-p)*2 - cost > 9/2 ↔ 3*p > 5/2+cost) ∧
    (p*5 + (1-p)*4) - (p*5 + (1-p)*2) = 2*(1-p) := by
  constructor
  · constructor <;> intro <;> linarith
  constructor
  · constructor <;> intro <;> linarith
  · ring

def visits (q : ℕ) (a b c d : Bool) : Finset (ZMod 20) :=
  let q₀ : ZMod 20 := q
  let q₁ := pilot 1 a q₀
  let q₂ := pilot 1 b q₁
  let q₃ := pilot 1 c q₂
  let q₄ := pilot 1 d q₃
  {q₀,q₁,q₂,q₃,q₄}

theorem exact_paths :
    (visits 3 false false true false).card = 5 ∧
    (visits 3 true true false true).card = 4 ∧
    (visits 3 false false false false).card = 5 ∧
    (visits 3 true true true true).card = 2 := by decide

-- P and Q are conditional message probabilities under the two phases.
theorem signal_bound (P Q : ℝ) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (a b : ℕ) (ha : a ≤ 5) (hb : b ≤ 5) (loss : a ≤ 4 ∨ b ≤ 4) :
    (P*a + Q*b)/2 ≤ max ((5*P+4*Q)/2) ((4*P+5*Q)/2) := by
  have ha' : (a:ℝ) ≤ 5 := by exact_mod_cast ha
  have hb' : (b:ℝ) ≤ 5 := by exact_mod_cast hb
  rcases loss with h|h
  · have ha4 : (a:ℝ) ≤ 4 := by exact_mod_cast h
    apply le_max_of_le_right
    nlinarith
  · have hb4 : (b:ℝ) ≤ 4 := by exact_mod_cast h
    apply le_max_of_le_left
    nlinarith

theorem signal_envelope (P Q : ℝ) :
    max ((5*P+4*Q)/2) ((4*P+5*Q)/2) = (9/4)*P + (9/4)*Q + (1/4)*|P-Q| := by
  rcases le_total P Q with h|h
  · rw [max_eq_right (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]
    ring

theorem signal_value {ι : Type*} (s : Finset ι) (P Q : ι → ℝ)
    (hp : ∑ i ∈ s, P i = 1) (hq : ∑ i ∈ s, Q i = 1) :
    (∑ i ∈ s, max ((5*P i+4*Q i)/2) ((4*P i+5*Q i)/2)) =
      9/2 + ((∑ i ∈ s, |P i-Q i|)/2)/2 := by
  simp_rw [signal_envelope]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, hp, hq]
  ring

-- With phase 0, the four drive bits are 0101. XOR with them is a
-- bijective relabelling of the 16 available tapes by their mismatches.
abbrev Tape := Bool × Bool × Bool × Bool

def cells (w : Tape) := (visits 3 w.1 w.2.1 w.2.2.1 w.2.2.2).card
def flip (w : Tape) : Tape := (!w.1, !w.2.1, !w.2.2.1, !w.2.2.2)

theorem all_tapes (w : Tape) :
    cells w ≤ 5 ∧ cells (flip w) ≤ 5 ∧ (cells w ≤ 4 ∨ cells (flip w) ≤ 4) := by
  rcases w with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def yieldAt (P Q : ℝ) (w : Tape) := (P*cells w + Q*cells (flip w))/2
def chooseTape (P Q : ℝ) : Tape :=
  if Q ≤ P then (false,false,true,false) else (true,true,false,true)

theorem best_tape (P Q : ℝ) :
    yieldAt P Q (chooseTape P Q) = max ((5*P+4*Q)/2) ((4*P+5*Q)/2) := by
  obtain ⟨h₁,h₂,_⟩ := exact_paths
  unfold chooseTape
  split
  · change (P*(visits 3 false false true false).card +
        Q*(visits 3 true true false true).card)/2 = _
    rw [h₁, h₂, max_eq_left (by linarith)]
    push_cast
    ring
  · change (P*(visits 3 true true false true).card +
        Q*(visits 3 false false true false).card)/2 = _
    rw [h₁, h₂, max_eq_right (by linarith)]
    push_cast
    ring

theorem channel_optimum {ι : Type*} (s : Finset ι) (P Q : ι → ℝ)
    (hp : ∑ i ∈ s, P i = 1) (hq : ∑ i ∈ s, Q i = 1)
    (hp' : ∀ i ∈ s, 0 ≤ P i) (hq' : ∀ i ∈ s, 0 ≤ Q i) :
    IsGreatest (Set.range (fun f : ι → Tape => ∑ i ∈ s, yieldAt (P i) (Q i) (f i)))
      (9/2 + ((∑ i ∈ s, |P i-Q i|)/2)/2) := by
  rw [← signal_value s P Q hp hq]
  constructor
  · refine ⟨fun i => chooseTape (P i) (Q i), ?_⟩
    exact Finset.sum_congr rfl (fun i _ => best_tape (P i) (Q i))
  · rintro _ ⟨f, rfl⟩
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨ha,hb,h⟩ := all_tapes (f i)
    exact signal_bound _ _ (hp' i hi) (hq' i hi) _ _ ha hb h

-- On every fourth complete row, all binary strokes are the same.
-- A local rotor with period 4*m retains a quotient phase modulo m.
theorem private_phases {ι : Type*} (sites : Finset ι) (m j a : ι → ℕ)
    (hj : ∀ i ∈ sites, j i < m i) (ha : ∀ i ∈ sites, a i < m i)
    (pp : Set.Pairwise (↑sites : Set ι) (fun i k => Nat.Coprime (m i) (m k))) :
    ∃ s < ∏ i ∈ sites, m i, ∀ i ∈ sites, (s + j i) % m i = a i := by
  let r := fun i => a i + m i - j i
  have nz : ∀ i ∈ sites, m i ≠ 0 := fun i hi => Nat.ne_of_gt (Nat.zero_lt_of_lt (hj i hi))
  let s := Nat.chineseRemainderOfFinset r m sites nz pp
  refine ⟨s.val, Nat.chineseRemainderOfFinset_lt_prod r m nz pp, ?_⟩
  intro i hi
  have he := (s.property i hi).add_right (j i)
  change (s.val + j i) % m i = (r i + j i) % m i at he
  rw [show r i + j i = a i + m i by unfold r; have := hj i hi; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (ha i hi)] at he
  exact he

theorem every_mask {ι : Type*} (sites : Finset ι) (m j b : ι → ℕ) (want : ι → Bool)
    (hm : ∀ i ∈ sites, 5 ≤ m i) (hj : ∀ i ∈ sites, j i < m i)
    (hb : ∀ i ∈ sites, b i < 4)
    (pp : Set.Pairwise (↑sites : Set ι) (fun i k => Nat.Coprime (m i) (m k))) :
    ∃ s < ∏ i ∈ sites, m i, ∀ i ∈ sites,
      (4 * ((s + j i) % m i) + b i < m i ↔ want i = true) := by
  let a := fun i => if want i then 0 else m i - 1
  have ha : ∀ i ∈ sites, a i < m i := by
    intro i hi
    have := hm i hi
    unfold a
    split <;> omega
  obtain ⟨s, small, h⟩ := private_phases sites m j a hj ha pp
  refine ⟨s, small, ?_⟩
  intro i hi
  have h₁ := hm i hi
  have h₂ := hb i hi
  rw [h i hi]
  unfold a
  cases want i <;> simp <;> omega

end
end KitInvasion
