import Mathlib

namespace KitOutage

-- An arc between two depleted sites. Adjacent entries are the two
-- queues next to an active site. The label counts settled pairs.
def valid : List ℤ → Prop
  | [] => True
  | a :: xs => (-1 ≤ a ∧ a ≤ 1) ∧ valid xs

def blanks : List ℤ → ℤ
  | [] => 0
  | a :: xs => (if a = 0 then 1 else 0) + blanks xs

def tilt : List ℤ → ℤ
  | [] => 0
  | a :: xs => xs.length * a - xs.sum + tilt xs

def potential (xs : List ℤ) : ℤ :=
  (xs.length : ℤ)^2 - xs.sum^2 + 2 * tilt xs

def oddLoad (xs : List ℤ) : ℤ := ((xs.length : ℤ) + xs.sum) % 2

inductive Step : List ℤ → List ℤ → ℤ → Prop
  | here (a b : ℤ) (xs : List ℤ) (ha : 0 ≤ a) (hb : b ≤ 0) :
      Step (a :: b :: xs) ((a-1) :: (b+1) :: xs)
        ((if a = 1 then 1 else 0) + (if b = -1 then 1 else 0))
  | there (c : ℤ) {xs ys : List ℤ} {k : ℤ} (s : Step xs ys k) :
      Step (c :: xs) (c :: ys) k

def quiet (xs : List ℤ) := ¬ ∃ ys k, Step xs ys k

inductive Finish : List ℤ → ℤ → ℤ → Prop
  | stop {xs} (h : quiet xs) : Finish xs 0 0
  | post {xs ys k p r} (s : Step xs ys k) (tail : Finish ys p r) :
      Finish xs (p+1) (r+k)

variable {xs ys : List ℤ} {k p r : ℤ}

theorem empty_can_post : Step [0,0] [-1,1] 0 := Step.here 0 0 [] (by decide) (by decide)

theorem step_laws (s : Step xs ys k) (v : valid xs) :
    valid ys ∧ ys.length = xs.length ∧ ys.sum = xs.sum ∧
      tilt ys = tilt xs - 2 ∧ 2*k = 2 + blanks ys - blanks xs := by
  induction s with
  | here a b t ha hb =>
    simp only [valid] at v ⊢
    obtain ⟨⟨_, aa⟩, ⟨bb, _⟩, vt⟩ := v
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, vt⟩, rfl, ?_, ?_, ?_⟩
    · simp only [List.sum_cons]; omega
    · simp only [tilt, List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons]; ring
    · simp only [blanks]; split_ifs <;> omega
  | there a s ih =>
    simp only [valid] at v ⊢
    obtain ⟨vw, hl, hs, ht, hb⟩ := ih v.2
    refine ⟨⟨v.1, vw⟩, ?_, ?_, ?_, ?_⟩
    · simp [hl]
    · simp [hs]
    · simp only [tilt, hl, hs, ht]; ring
    · simp only [blanks]; omega

theorem potential_step (s : Step xs ys k) (v : valid xs) :
    potential ys = potential xs - 4 ∧ oddLoad ys = oddLoad xs := by
  obtain ⟨_, hl, hs, ht, _⟩ := step_laws s v
  simp only [potential, oddLoad, hl, hs, ht]
  exact ⟨by ring, trivial⟩

theorem sum_cap (v : valid xs) : xs.sum ≤ (xs.length : ℤ) := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [valid] at v
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have := ih v.2
    omega

theorem extend_potential (a : ℤ) :
    potential (a :: xs) = potential xs +
      2*(1+a)*((xs.length : ℤ)-xs.sum) + (1-a^2) := by
  simp only [potential, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, tilt]
  ring

theorem nonnegative (v : valid xs) : 0 ≤ potential xs := by
  induction xs with
  | nil => simp [potential, tilt]
  | cons a t ih =>
    simp only [valid] at v
    have h := sum_cap v.2
    have base := ih v.2
    rw [extend_potential]
    obtain ⟨⟨ha, ha'⟩, _⟩ := v
    interval_cases a <;> linarith

theorem finish_exists (v : valid xs) : ∃ p r, Finish xs p r := by
  generalize hm : (potential xs).toNat = m
  induction m using Nat.strong_induction_on generalizing xs with
  | ind m ih =>
    by_cases blocked : quiet xs
    · exact ⟨0, 0, .stop blocked⟩
    unfold quiet at blocked
    obtain ⟨ys, k, s⟩ := not_not.mp blocked
    have vy := (step_laws s v).1
    have h0 := nonnegative vy
    have decrease := (potential_step s v).1
    obtain ⟨p, r, h⟩ := ih (potential ys).toNat (by omega) vy rfl
    exact ⟨p+1, r+k, .post s h⟩

theorem tail_quiet {a : ℤ} (h : quiet (a :: xs)) : quiet xs := by
  rintro ⟨ys, k, s⟩
  exact h ⟨_, _, .there a s⟩

theorem packed_tail {a : ℤ} (v : valid (a :: xs)) (h : quiet (a :: xs)) (ha : 0 ≤ a) :
    xs.sum = (xs.length : ℤ) ∧ blanks xs = 0 := by
  induction xs generalizing a with
  | nil => simp [blanks]
  | cons b t ih =>
    simp only [valid] at v
    have pos : 0 < b := by
      by_contra! bad
      exact h ⟨_, _, .here a b t ha bad⟩
    have hb : b = 1 := by omega
    obtain ⟨hs, he⟩ := ih v.2 (tail_quiet h) pos.le
    simp [blanks, he, hs, hb, add_comm]

theorem terminal (v : valid xs) (h : quiet xs) :
    potential xs = oddLoad xs ∧ blanks xs = oddLoad xs := by
  induction xs with
  | nil => simp [potential, oddLoad, tilt, blanks]
  | cons a t ih =>
    have v' : valid t := (show (-1 ≤ a ∧ a ≤ 1) ∧ valid t from v).2
    obtain ⟨hp, he⟩ := ih v' (tail_quiet h)
    rw [extend_potential, hp]
    by_cases lo : a = -1
    · subst a
      simp only [blanks, oddLoad, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at *
      constructor <;> norm_num
      omega
    have bound : a = 0 ∨ a = 1 := by simp only [valid] at v; omega
    obtain ⟨hs, hz⟩ := packed_tail v h (by omega)
    rcases bound with rfl | rfl <;>
      simp only [blanks, oddLoad, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, hs, hz] <;>
      constructor <;> norm_num <;> omega

-- Every maximal schedule earns this same number of real settlements.
theorem outcome (v : valid xs) (h : Finish xs p r) :
    4*p = potential xs - oddLoad xs ∧
    4*r = potential xs + oddLoad xs - 2*blanks xs := by
  induction h with
  | stop q =>
    obtain ⟨hp, he⟩ := terminal v q
    omega
  | post s tail ih =>
    obtain ⟨vy, _, _, _, hb⟩ := step_laws s v
    obtain ⟨hd, ho⟩ := potential_step s v
    obtain ⟨hp, hr⟩ := ih vy
    omega

theorem unique_counts {p' r' : ℤ} (v : valid xs)
    (h : Finish xs p r) (other : Finish xs p' r') : p = p' ∧ r = r' := by
  have := outcome v h
  have := outcome v other
  omega

-- The balancing term cancels under a reversal of all port choices.
def flip (xs : List ℤ) := xs.map (-·)

theorem flip_laws (xs : List ℤ) :
    (flip xs).length = xs.length ∧ (flip xs).sum = -xs.sum ∧
      blanks (flip xs) = blanks xs ∧ tilt (flip xs) = -tilt xs ∧
      (valid (flip xs) ↔ valid xs) := by
  induction xs with
  | nil => simp [flip, blanks, tilt, valid]
  | cons a t ih =>
    obtain ⟨hl, hs, hb, ht, hv⟩ := ih
    change (_ :: flip t).length = _ ∧ (_ :: flip t).sum = _ ∧
      blanks (-a :: flip t) = _ ∧ tilt (-a :: flip t) = _ ∧ (valid (-a :: flip t) ↔ _)
    simp only [List.length_cons, List.sum_cons, hl, hs, blanks, hb, neg_eq_zero, tilt, ht, valid, hv]
    refine ⟨trivial, by ring, trivial, by ring, ?_⟩
    constructor <;> rintro ⟨h, v⟩ <;> exact ⟨by omega, v⟩

theorem paired {p' r' : ℤ} (v : valid xs) (h : Finish xs p r)
    (other : Finish (flip xs) p' r') :
    2*(r+r') = (xs.length : ℤ)^2-xs.sum^2 + oddLoad xs - 2*blanks xs := by
  obtain ⟨hl, hs, hb, ht, hv⟩ := flip_laws xs
  have ho : oddLoad (flip xs) = oddLoad xs := by unfold oddLoad; rw [hl, hs]; omega
  have e := (outcome v h).2
  have e' := (outcome (hv.mpr v) other).2
  unfold potential at e e'
  rw [hl, hs, hb, ht, ho] at e'
  linarith

-- A row label t = k - h_i puts a consuming post in the very next
-- layer after either prerequisite. The labels are reconstructed.
theorem layers (i j q k : ℤ) (shift : j = i+q) :
    k+q-j = k-i ∧ (k-1+q)-j = k-i-1 ∧ (k-1-q)-i = k-j-1 := by omega

-- Mean over all cut locations. Only the sum of the initial tilts must
-- vanish. Rotation counting and the common blank count are in the note.
theorem average {ι : Type*} (s : Finset ι) (row : ι → List ℤ) (posts paid : ι → ℤ)
    (n h z : ℤ) (ev : h % 2 = 0)
    (validRows : ∀ i ∈ s, valid (row i))
    (runs : ∀ i ∈ s, Finish (row i) (posts i) (paid i))
    (lengths : ∀ i ∈ s, ((row i).length : ℤ) = n)
    (sums : ∀ i ∈ s, (row i).sum = h)
    (empty : ∀ i ∈ s, blanks (row i) = z)
    (unbiased : ∑ i ∈ s, tilt (row i) = 0) :
    4*(∑ i ∈ s, paid i) = (s.card : ℤ)*(n^2-h^2+n%2-2*z) := by
  have each : ∀ i ∈ s, 4*paid i = (n^2-h^2+n%2-2*z) + 2*tilt (row i) := by
    intro i hi
    have eq := (outcome (validRows i hi) (runs i hi)).2
    unfold potential oddLoad at eq
    rw [lengths i hi, sums i hi, empty i hi, show (n+h)%2 = n%2 by omega] at eq
    linarith
  rw [Finset.mul_sum, Finset.sum_congr rfl each, Finset.sum_add_distrib,
      ← Finset.mul_sum, unbiased, Finset.sum_const, nsmul_eq_mul]
  ring

-- An edge carrying the difference of two adjacent signs needs no leader.
def traces : List ℤ → ℤ → ℤ → Prop
  | [], a, b => a = b
  | q :: t, a, b => traces t (a+q) b

theorem trace_sum (xs : List ℤ) (a b : ℤ) : traces xs a b ↔ a + xs.sum = b := by
  induction xs generalizing a with
  | nil => simp [traces]
  | cons q t ih => simp only [traces, ih, List.sum_cons, add_assoc]

theorem closes (xs : List ℤ) (a : ℤ) : traces xs a a ↔ xs.sum = 0 := by
  rw [trace_sum]; omega

-- An interval with offset of magnitude at least two is strictly worse
-- than the minimum offset of the same parity after tilt cancellation.
theorem arc_loss (s t : ℤ) (ht : -1 ≤ t ∧ t ≤ 1) (hs : 2 ≤ |s|)
    (parity : s%2 = t%2) : 4 ≤ s^2 - t^2 := by
  have bound : 2 ≤ s ∨ s ≤ -2 := by
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h] at hs; omega
    · rw [abs_of_nonpos h] at hs; omega
  have lifted : t = 0 ∨ 3 ≤ s ∨ s ≤ -3 := by omega
  rcases lifted with h | h | h
  · subst t
    rcases bound with b | b <;> nlinarith
  · nlinarith
  · nlinarith

-- Arbitrary local stock, including all-positive stocks. No clock or
-- prescribed order appears in the maximality test. Rank only witnesses
-- acyclicity of the zero-cost dependency edges.
theorem advance {ι : Type*} (edge : ι → ι → Prop) (cost : ι → ι → ℕ)
    (rank cap x y : ι → ℕ)
    (acyclic : ∀ i j, edge i j → cost i j = 0 → rank j < rank i)
    (under : ∀ i, y i ≤ cap i)
    (feasible : ∀ i j, edge i j → y i ≤ y j + cost i j)
    (gap : ∃ i, x i < y i) :
    ∃ i, x i < y i ∧ x i < cap i ∧ ∀ j, edge i j → x i < x j + cost i j := by
  classical
  have first : ∃ m, ∃ i, x i < y i ∧ x i = m := by
    obtain ⟨i, hi⟩ := gap
    exact ⟨x i, i, hi, rfl⟩
  have second : ∃ k, ∃ i, x i < y i ∧ x i = Nat.find first ∧ rank i = k := by
    obtain ⟨i, hi, he⟩ := Nat.find_spec first
    exact ⟨rank i, i, hi, he, rfl⟩
  obtain ⟨i, hi, he, hr⟩ := Nat.find_spec second
  refine ⟨i, hi, lt_of_lt_of_le hi (under i), ?_⟩
  intro j e
  by_contra! blocked
  have f := feasible i j e
  have short : x j < y j := by omega
  have mx : Nat.find first ≤ x j := Nat.find_min' first ⟨j, short, rfl⟩
  have same : x j = Nat.find first := by omega
  have mr : Nat.find second ≤ rank j := Nat.find_min' second ⟨j, short, same, rfl⟩
  have := acyclic i j e (by omega)
  omega

-- Independent four-site preparations. The finite gross work table is
-- computed in kit_outage.py, in units of 1/2048. No signs are fixed.
noncomputable def marginal (f : ℝ) := 47 + 504*f + 3*f^2 - 56*f^3

theorem margin_from_table (f : ℝ) :
    (7607-7560)*(1-f)^3 +
    (2*(7934-7607)+(7598-7607))*f*(1-f)^2 +
    (2*(8206-7934)+(8206-7598))*f^2*(1-f) +
    (8704-8206)*f^3 = marginal f := by unfold marginal; ring

theorem margin_bounds (f : ℝ) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    47 + 448*f ≤ marginal f ∧ marginal f ≤ 498 := by
  have h1 : 0 ≤ f^2 := sq_nonneg _
  have h3 : 0 ≤ (1-f)*(451-53*f-56*f^2) :=
    mul_nonneg (by linarith) (by nlinarith)
  unfold marginal
  constructor
  · nlinarith [mul_nonneg hf (show 0 ≤ 1-f^2 by nlinarith)]
  · linarith

-- Each founder pays a quarter only if an initially fair actuator
-- changes orientation at a disagreement. The two half factors are
-- independent. Gross group work is divided evenly before personal fees.
theorem fee : (1:ℝ)/4*(1/2)*(1/2) = 1/16 := by norm_num

theorem individual_loss (f : ℝ) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    marginal f / 2048 / 4 - 1/16 ≤ -14/8192 := by
  linarith [(margin_bounds f hf hf').2]

theorem group_margin :
    (17:ℝ)/4 - 4*(1/16) - 511/128 = 1/128 ∧
    (17:ℝ)/4 - 4*(1/16) - 945/256 = 79/256 ∧
    (17:ℝ)/4 - 4*(1/8) < 511/128 := by norm_num

theorem price_interval (c : ℝ) :
    (498/8192 < c/2 ∧ 511/128 < 17/4-4*(c/2)) ↔ 249/2048 < c ∧ c < 33/256 := by
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

noncomputable def advantage (f u : ℝ) := u*(79/1024)+(1-u)*(marginal f/8192-1/16)

theorem recruitment (f u : ℝ) :
    0 < advantage f u ↔ 512-marginal f < u*(1144-marginal f) := by
  unfold advantage
  constructor <;> intro h <;> linarith

theorem rare (u : ℝ) : 0 < advantage 0 u ↔ 465/1097 < u := by
  rw [recruitment]; unfold marginal; constructor <;> intro h <;> linarith

theorem resident (u : ℝ) : 0 < advantage 1 u ↔ 7/323 < u := by
  rw [recruitment]; unfold marginal; constructor <;> intro h <;> linarith

theorem spreads (f u : ℝ) (hf : 0 < f) (hf' : f ≤ 1)
    (hu : 465/1097 ≤ u) : 0 < advantage f u := by
  rw [recruitment]
  have h := margin_bounds f hf.le hf'
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1144-marginal f by linarith)]

theorem frequency_gain (f a b : ℝ) (hf : 0 < f) (hf' : f < 1)
    (hb : 0 < b) (h : b < a) : f < f*a/(f*a+(1-f)*b) := by
  have den : 0 < f*a+(1-f)*b :=
    add_pos (mul_pos hf (by linarith)) (mul_pos (by linarith) hb)
  rw [lt_div_iff₀ den]
  linarith [mul_pos (mul_pos hf (sub_pos.mpr hf')) (sub_pos.mpr h)]

-- Every triple extends in exactly one way to either four-site parity.
theorem completion (a b c target : Bool) :
    ∃! d : Bool, (a ^^ b ^^ c ^^ d) = target := by
  refine ⟨a ^^ b ^^ c ^^ target, ?_, ?_⟩
  · decide +revert
  · intro d h
    revert h
    decide +revert

noncomputable def mix (t lo hi : ℝ) := (1-t)*lo+t*hi

theorem parity_margin (t : ℝ) :
    mix t (163/32) (93/32) - mix t (329/64) (91/32) = (7*t-3)/64 := by
  unfold mix; ring

theorem parity_selection (t : ℝ) :
    mix t (329/64) (91/32) < mix t (163/32) (93/32) ↔ 3/7 < t := by
  have h := parity_margin t
  constructor <;> intro h' <;> linarith

-- The endpoint and tie checks in the finite table suffice for every mixture.
theorem envelope (a b t : ℝ) (h0 : a ≤ 329/64) (h1 : b ≤ 93/32)
    (tie : mix (3/7) a b ≤ mix (3/7) (163/32) (93/32))
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (t ≤ 3/7 → mix t a b ≤ mix t (329/64) (91/32)) ∧
    (3/7 ≤ t → mix t a b ≤ mix t (163/32) (93/32)) := by
  unfold mix at *
  constructor
  · intro h
    linarith [mul_le_mul_of_nonneg_left h0 (show 0 ≤ 3-7*t by linarith),
      mul_le_mul_of_nonneg_left tie ht]
  · intro h
    linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 7*t-3 by linarith),
      mul_le_mul_of_nonneg_left tie (sub_nonneg.mpr ht')]

theorem common_shock (c : ℝ) :
    mix c (1/128) (-1/4) = (1-33*c)/128 ∧
    (0 < mix c (1/128) (-1/4) ↔ c < 1/33) := by
  unfold mix
  exact ⟨by ring, by constructor <;> intro h <;> linarith⟩

end KitOutage
