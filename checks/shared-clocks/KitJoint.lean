import KitOutage
import KitInvasion

namespace KitJoint
noncomputable section

-- With the same posting budget everywhere, an acyclic set of zero-cost
-- dependencies admits no short terminal execution.
theorem uniform_finish {ι : Type*} (edge : ι → ι → Prop) (cost : ι → ι → ℕ)
    (rank x : ι → ℕ) (B : ℕ)
    (acyclic : ∀ i j, edge i j → cost i j = 0 → rank j < rank i)
    (bound : ∀ i, x i ≤ B)
    (done : ¬ ∃ i, x i < B ∧ ∀ j, edge i j → x i < x j + cost i j) :
    ∀ i, x i = B := by
  intro i
  by_contra ne
  have short : x i < B := lt_of_le_of_ne (bound i) ne
  obtain ⟨j, _, hj, free⟩ := KitOutage.advance edge cost rank (fun _ => B) x (fun _ => B)
    acyclic (fun _ => le_rfl) (fun _ _ _ => Nat.le_add_right _ _) ⟨i,short⟩
  exact done ⟨j,hj,free⟩

theorem settlement_count (B : ℕ) (q : ℤ) :
    min (B + if q = 1 then 1 else 0) (B + if q = -1 then 1 else 0) = B := by
  split_ifs <;> omega

theorem tickets (cells moved sensor : ℤ) (hc : 0 ≤ cells ∧ cells ≤ 24)
    (hm : 0 ≤ moved ∧ moved ≤ 1) (hp : 0 ≤ sensor ∧ sensor ≤ 1) :
    0 < 8+8*cells-4*moved-sensor ∧ 8+8*cells-4*moved-sensor ≤ 200 := by omega

-- One extra local post gives a fifth or sixth fuel visit, including setup.
-- The first five consecutive visits under complementary signs cannot all
-- be fresh under both drives, regardless of the preselected commands.
theorem tape_collision {A : Type*} [AddCommGroup A] (v q : A) (a b c d : Bool) :
    KitInvasion.repeats v q a b c d ∨
      KitInvasion.repeats v q (!a) (!b) (!c) (!d) :=
  KitInvasion.blind_pair v q q a b c d

theorem private_return (M q : ℕ) (hm : 6 ≤ M) :
    Set.InjOn (fun i : ℕ => (i+q)%M) (Set.Iio 6) := by
  intro i hi j hj h
  exact KitInvasion.free_distinct M q i j (lt_of_lt_of_le hi hm) (lt_of_lt_of_le hj hm) h

-- Every prefix permutes the starting phase. A mismatch adjacent to
-- any other command forces some start to revisit a cell two steps later.
theorem prefix_step {A : Type*} [AddCommGroup A] (v : A) (a : Bool) :
    Function.Surjective (KitInvasion.pilot v a) := by
  intro q
  refine ⟨KitInvasion.kick a (q-v), ?_⟩
  cases a <;> simp [KitInvasion.pilot, KitInvasion.kick]

theorem pair_revisit {A : Type*} [AddCommGroup A] (v : A) (a b : Bool)
    (bad : a = true ∨ b = true) :
    ∃ q : A, KitInvasion.pilot v b (KitInvasion.pilot v a q) = q := by
  cases a <;> cases b
  · simp at bad
  · exact ⟨0, by simp [KitInvasion.pilot, KitInvasion.kick]⟩
  · exact ⟨v, by simp [KitInvasion.pilot, KitInvasion.kick]⟩
  · exact ⟨0, by simp [KitInvasion.pilot, KitInvasion.kick]⟩

theorem full_coverage_needs_prediction {A : Type*} [AddCommGroup A] (v : A)
    (pre : A → A) (onto : Function.Surjective pre) (a b : Bool)
    (fresh : ∀ q, KitInvasion.pilot v b (KitInvasion.pilot v a (pre q)) ≠ pre q) :
    a = false ∧ b = false := by
  by_contra! h
  have bad : a = true ∨ b = true := by cases a <;> cases b <;> simp_all
  obtain ⟨z,hz⟩ := pair_revisit v a b bad
  obtain ⟨q,rfl⟩ := onto z
  exact fresh q hz

theorem count_closure {ι : Type*} [Fintype ι] (next : Equiv.Perm ι) (p : ι → ℤ) :
    ∑ i, (p (next i) - p i) = 0 := by
  rw [Finset.sum_sub_distrib, Equiv.sum_comp next p, sub_self]

-- A front has two possible donors on each side, chosen by distance.
def gap (g0 g1 g3 g4 fee : ℝ) := (3*(g4-g0)+g3-g1)/16-2*fee

theorem window_account (g0 g1 g2 g3 g4 a b base : ℝ) :
    (base+(g1+g2+g3+g4)/16-a) + (base+(g2+g3+2*g4)/16-a) -
    ((base+(g0+g1+g2+g3)/16-b) + (base+(2*g0+g1+g2)/16-b)) =
      gap g0 g1 g3 g4 (a-b) := by unfold gap; ring

-- A blind link loses l in expected gross work if jams are provisionally
-- ignored. Allow any further nonnegative losses at zero or one reader.
theorem blind_gap (l j0 j1 fee : ℝ) (hl : 1/2 ≤ l) (h0 : 0 ≤ j0)
    (h1 : 0 ≤ j1) (hc : fee ≤ 1/8) :
    3/16 ≤ gap (44-4*l-j0) (44-3*l-j1) (44-l) 44 fee := by
  unfold gap
  linarith

theorem informed_gap (g0 g1 g3 g4 fee h l0 l1 l3 : ℝ)
    (h0 : h ≤ l0) (h1 : 0 ≤ l1) (h3 : l3 ≤ h) :
    gap g0 g1 g3 g4 fee + h/8 ≤ gap (g0-l0) (g1-l1) (g3-l3) g4 fee := by
  unfold gap
  linarith

theorem sensor_then_reader :
    let g : ℝ := 32*(1-1/20)*(1-1/64)
    let l : ℝ := (44-40/64-g)/4
    l = 269/80 ∧ gap g (g+l) (g+3*l) (g+4*l) (1/16) = 1803/640 ∧
      gap (44-40/64) (44-40/64) 44 44 (1/16) = 1/32 := by
  norm_num [gap]

-- With T units lost at a jam, the two relevant jam probabilities
-- against a free switch are both 1/64. The reader pays 1/16.
theorem release (base T : ℝ) :
    gap (base-T/64) (base-T/64) base base (1/16) = (T-32)/256 := by
  unfold gap
  ring

theorem opposite_drift (M : ℝ) (hm : 0 < M) :
    (32*(1-1/M)-32)/256 = -1/(8*M) ∧ -1/(8*M) < 0 ∧
    gap (44-40/64) (44-40/64) 44 44 (1/16) = 1/32 := by
  refine ⟨by field_simp; ring, div_neg_of_neg_of_pos (by norm_num) (by positivity), ?_⟩
  norm_num [gap]

theorem nearest : (44-(44-40/64))/16-(1/16:ℝ) = -3/128 := by norm_num

-- In a random group of four, independently responsive with probability f,
-- the jam loss is 40*(1-f²)²/64. Replacing one member by a reader saves
-- 40*f*(1-f²)/64 for the group. The focal carrier receives one quarter.
theorem mixed_difference (f : ℝ) :
    40*((1-f^2)*(1-f^2) - (1-f)*(1-f^2))/64 =
      40*f*(1-f^2)*(1-f)/64 := by ring

theorem mixed_loss (f : ℝ) (hf : 0 ≤ f) :
    40*f*(1-f^2)/256 - 1/16 < 0 := by
  have h := mul_nonneg (sq_nonneg (f-3/5)) (show 0 ≤ f+6/5 by linarith)
  by_cases low : f < 2/5
  · nlinarith [pow_nonneg hf 3]
  · by_cases eq : f = 2/5
    · rw [eq]; norm_num
    · have strict : 2/5 < f := lt_of_le_of_ne (le_of_not_gt low) (Ne.symm eq)
      linarith

theorem prediction_first (loss : ℝ) (hl : 1/2 ≤ loss) :
    1/16 ≤ loss/4 - 1/16 := by linarith

-- A deterministic gate has h,k in {0,1,2} left choices for each of
-- the two incoming signs across its two possible switch settings.
def jamAll (a b : ℝ) := ((a*b)^2+((1-a)*(1-b))^2)/8
def jamOne (a b : ℝ) := (a*b^2+(1-a)^2*(1-b))/16

theorem switch_fee (a b charge : ℝ)
    (h : (|a-1/2| + |b-1/2|)/16 ≤ charge) : |a-b|/16 ≤ charge := by
  have h' := abs_sub_le a (1/2) b
  rw [abs_sub_comm (1/2) b] at h'
  linarith

theorem finite_gate_bound (a b : ℝ) (ha : a = 0 ∨ a = 1/2 ∨ a = 1)
    (hb : b = 0 ∨ b = 1/2 ∨ b = 1)
    (other : ¬ ((a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1))) (c : ℝ)
    (hc : |a-b|/16 ≤ c) :
    1/32 ≤ gap (44-40*jamAll a b) (44-40*jamOne a b) 44 44 (1/16-c) := by
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    norm_num [gap, jamAll, jamOne, abs_of_nonpos, abs_of_nonneg] at * <;> linarith

-- Same-polarity intermittent rivals. e is the chance that a switch
-- defaults to a fair latch. a, b, c are the all-default probabilities
-- on specified pairs, triples, and the entire exchangeable window.
def j0 (a b c : ℝ) := (4*a-4*b+c)/64
def j1 (a b : ℝ) := (2*a-b)/64
def contrast (e a b c : ℝ) := (5*(14*a-13*b+3*c)-16*e)/128

theorem jam_expansion (x y z w : ℝ) :
    x*z*(1-y/2)*(1-w/2)/16 =
      (4*(x*z)-2*(x*y*z)-2*(x*z*w)+x*y*z*w)/64 ∧
    x*z*(1-y/2)/32 = (2*(x*z)-x*y*z)/64 := by
  constructor <;> ring

theorem moment_gap (e a b c : ℝ) :
    gap (44-40*j0 a b c) (44-40*j1 a b) 44 44 (e/16) =
      contrast e a b c := by
  unfold gap j0 j1 contrast
  ring

theorem only_fourth (e a b c d : ℝ) :
    contrast e a b c - contrast e a b d = 15*(c-d)/128 := by unfold contrast; ring

theorem twist :
    let e : ℝ := 5/16
    contrast e (e^2) (e^3) (2*e^4) = 4535/4194304 ∧
    contrast e (e^2) (e^3) 0 = -605/524288 ∧
    contrast e (e^2) (e^3) (e^4) = -305/8388608 := by
  norm_num [contrast]

-- Joint default weight on a proper subset of the four switches is
-- independent of the wiring. Complete the last local difference bit.
theorem parity_completion (a b c parity : Bool) :
    ∃! d : Bool, (a ^^ b ^^ c ^^ d) = parity := by
  refine ⟨a ^^ b ^^ c ^^ parity, ?_, ?_⟩
  · cases a <;> cases b <;> cases c <;> cases parity <;> decide
  · intro d h
    cases a <;> cases b <;> cases c <;> cases parity <;> cases d <;> simp_all

theorem twist_ring (a b c d twist : Bool) :
    ((a ^^ b ^^ twist) ^^ (b ^^ c) ^^ (c ^^ d) ^^ (d ^^ a)) = twist := by
  decide +revert

-- A static mixture of a common gate with independent gates.
def shield (s e : ℝ) :=
  contrast e (s*e+(1-s)*e^2) (s*e+(1-s)*e^3) (s*e+(1-s)*e^4)

theorem factor (s e : ℝ) :
    shield s e = e/128*(20*s-16+5*(1-s)*e*(2-e)*(7-3*e)) := by
  unfold shield contrast
  ring

theorem protected_gap (s e : ℝ) (hs : 4/5 ≤ s) (hs' : s ≤ 1) (he : 0 < e) (he' : e ≤ 1) :
    0 < shield s e := by
  rw [factor]
  apply mul_pos (by positivity)
  have h2 : 0 < 2-e := by linarith
  have h7 : 0 < 7-3*e := by linarith
  rcases hs.eq_or_lt with eq|lt
  · rw [← eq]
    norm_num
    positivity
  · have : 0 ≤ 1-s := by linarith
    exact add_pos_of_pos_of_nonneg (by linarith) (by positivity)

theorem vulnerable (s : ℝ) (hs : 0 ≤ s) (hs' : s < 4/5) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ shield s e < 0 := by
  let e := (16-20*s)/140
  have he : 0 < e := by unfold e; linarith
  have hi : e ≤ 1 := by unfold e; linarith
  refine ⟨e,he,hi,?_⟩
  rw [factor]
  apply mul_neg_of_pos_of_neg (by positivity)
  have a : 0 ≤ 1-s := by linarith
  have b : 0 ≤ 2-e := by linarith
  have c : 0 ≤ 7-3*e := by linarith
  have h : 5*(1-s)*e*(2-e)*(7-3*e) ≤ 5*1*e*2*7 := by
    gcongr <;> linarith
  have eq : 140*e = 16-20*s := by unfold e; ring
  linarith

theorem sharp_shield (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∀ e : ℝ, 0 < e → e ≤ 1 → 0 < shield s e) ↔ 4/5 ≤ s := by
  constructor
  · intro h
    by_contra! low
    obtain ⟨e,he,hi,loss⟩ := vulnerable s hs low
    exact (h e he hi).not_gt loss
  · exact fun high e => protected_gap s e high hs'

-- Even a selector for the opposite polarity cannot reduce the above
-- same-polarity gap in this family of independent/common gate mixtures.
theorem opposite_gate (s e : ℝ) (hs : s ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1) :
    shield s e ≤ e/128*(20*s-16+5*(1-s)*(2-e)*(e*(7-3*e)+2*(1-e))) := by
  rw [factor]
  have h := mul_nonneg (mul_nonneg (mul_nonneg he (sub_nonneg.mpr hs))
    (show 0 ≤ 2-e by linarith)) (sub_nonneg.mpr he')
  linarith

open Filter in
theorem positive_fixation (x y : List ℝ) (up down : ℝ) (hd : 0 < down)
    (hg : 0 < up-down) (hx : ∀ t ∈ x, 0 < t) :
    ∃ p : ℝ, 0 < p ∧ Tendsto
      (fun k => 1/KitInvasion.scale (x ++ (List.replicate k (down/up) ++ y))) atTop
      (nhds p) := by
  have hu : 0 < up := by linarith
  have h := KitInvasion.positive_limit x y (down/up) (div_pos hd hu)
    ((div_lt_one hu).mpr (by linarith)) (by linarith [KitInvasion.scale_ge_one x hx])
    (List.prod_pos hx)
  exact ⟨_,h.2,h.1⟩

theorem suppressed (x y : List ℝ) (up down : ℝ) (hu : 0 < up)
    (hg : up-down < 0) (hx : ∀ t ∈ x, 0 < t) (hy : ∀ t ∈ y, 0 < t) (k : ℕ) :
    1/KitInvasion.scale (x ++ (List.replicate k (down/up) ++ y)) ≤
      (1/(down/up))^k / x.prod :=
  KitInvasion.rare_bound x y k (down/up) ((one_lt_div hu).mpr (by linarith)) hx hy

end
end KitJoint
