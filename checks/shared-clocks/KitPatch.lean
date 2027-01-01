import Mathlib

namespace KitPatch

-- Numerators of local residual means for a sign that stays or changes.
-- x,y,z,w encode actions on 00,01,10,11. Here z is a table entry.
def s (b : Bool) : ℤ := if b then -1 else 1
def same (x y z w : Bool) := 3*(s x+s w)-(s y+s z)
def changed (x y z w : Bool) := 3*(s y+s z)-(s x+s w)
def parity (x y z w : Bool) : Prop := x = w ∧ y = z ∧ x ≠ y
instance (x y z w : Bool) : Decidable (parity x y z w) := by
  unfold parity
  infer_instance

theorem sixteen : ∀ x y z w : Bool, ¬parity x y z w →
    (|same x y z w| ≤ 6 ∧ |changed x y z w| ≤ 6) := by decide

theorem no_pilot : ∀ x y : Bool,
    |same x y x y| ≤ 4 ∧ |changed x y x y| ≤ 4 := by decide

theorem two_parities : ∀ x y z w : Bool, parity x y z w →
    ((x = true ∧ y = false ∧ z = false ∧ w = true ∧
      same x y z w = -8 ∧ changed x y z w = 8) ∨
     (x = false ∧ y = true ∧ z = true ∧ w = false ∧
      same x y z w = 8 ∧ changed x y z w = -8)) := by decide

theorem convex (a b t c : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (ha : |a| ≤ c) (hb : |b| ≤ c) : |(1-t)*a+t*b| ≤ c := by
  rw [abs_le] at ha hb ⊢
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ha.1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ha.2)]

-- t = fraction of changed signs. A balanced cyclic word has t>0.
theorem only_alternation (t : ℝ) (ht : 0 < t) :
    (2*t-1 = 1 ↔ t = 1) ∧ 1-2*t ≠ 1 := by
  constructor
  · constructor <;> intro h <;> linarith
  · intro h
    linarith

theorem resolution (a k : ℕ) (ha : a ≤ 39) (hk : 0 < k) (h : k ≤ a) :
    1 - 2*((k : ℝ)/a) ≤ 37/39 ∧
    (k < a → 2*((k : ℝ)/a)-1 ≤ 37/39) := by
  have hp : 0 < (a : ℝ) := by exact_mod_cast (hk.trans_le h)
  constructor
  · have hh : a ≤ 39*k := by omega
    have e : (a : ℝ) ≤ 39*k := by exact_mod_cast hh
    field_simp
    linarith
  · intro hlt
    have hh : 39*k ≤ 38*a := by omega
    have e : 39*(k : ℝ) ≤ 38*a := by exact_mod_cast hh
    field_simp
    linarith

theorem fuel (p q : ℝ) :
    (1-p)*(1-q)+p*q = (1+(1-2*p)*(1-2*q))/2 := by ring

noncomputable def pay (r a c l u : ℝ) :=
  (18*((1+r*r)/2)+(1+r*l)/2+(1+r*u)/2)/20 - c - a/4

noncomputable def gap (r a c t u : ℝ) :=
  9/20*(1-r*r) + (t-r*u)/40 + c-3/16 + (a-1/4)/4

theorem boundary (r a c t u : ℝ) :
    pay 1 (1/4) (3/16) t r - pay r a c 1 u = gap r a c t u := by
  unfold pay gap
  ring

theorem raw (r a t u : ℝ) (hr : |r| ≤ 1/2) (ha : 0 ≤ a)
    (ht : -1 ≤ t) (hu : |u| ≤ 1) :
    1/20 ≤ gap r a 0 t u := by
  have m : |r*u| ≤ 1/2 := by
    rw [abs_mul]
    nlinarith [abs_nonneg r]
  have sq : r*r ≤ 1/4 := by
    rw [abs_le] at hr
    nlinarith
  unfold gap
  linarith [(abs_le.mp m).2]

theorem partial_rule (r a t u : ℝ) (hr : |r| ≤ 3/4) (ha : 0 ≤ a)
    (ht : -1 ≤ t) (hu : |u| ≤ 1) :
    29/320 ≤ gap r a (3/16) t u := by
  have m : |r*u| ≤ 3/4 := by
    rw [abs_mul]
    nlinarith [abs_nonneg r]
  have sq : r*r ≤ 9/16 := by
    rw [abs_le] at hr
    nlinarith
  unfold gap
  linarith [(abs_le.mp m).2]

noncomputable def edge (r t u : ℝ) := gap r (1/2-r/4) (3/16) t u

theorem reverse_rule (r t u : ℝ) (hr : -1 ≤ r) (hs : r ≤ 0)
    (ht : -1 ≤ t) (hu : -1 ≤ u) : 3/40 ≤ edge r t u := by
  unfold edge gap
  nlinarith [mul_nonneg (show 0 ≤ r+1 by linarith) (neg_nonneg.mpr hs)]

theorem backed (r u : ℝ) (hr : 0 ≤ r) (hs : r < 1) (hu : u ≤ 1) :
    0 < edge r 1 u := by
  unfold edge gap
  nlinarith

theorem exposed (r t u : ℝ) (hr : 0 ≤ r) (hs : r ≤ 18/19)
    (ht : -1 ≤ t) (hu : u ≤ 1) : 21/28880 ≤ edge r t u := by
  unfold edge gap
  nlinarith

theorem last_patch (r t u : ℝ) (hr : 0 ≤ r) (hs : r ≤ 37/39)
    (ht : -1 ≤ t) (hu : u ≤ 37/39) : 41/60840 ≤ edge r t u := by
  unfold edge gap
  nlinarith

theorem loss_before_extinction :
    edge (37/39) (-1) 1 = -(11/20280) ∧
    edge (19/20) (-1) (19/20) = -(9/16000) := by
  norm_num [edge, gap]

-- No direct progress by flipping just one entry of the idle rule.
theorem first_mutation (r a l u : ℝ) (hr : |r| ≤ 3/4) (ha : 1/8 ≤ a)
    (hl : |l| ≤ 1) (hu : |u| ≤ 1) :
    pay r a (3/16) l u < pay (1/2) 0 0 (-1) (-1) := by
  have bound : ∀ x : ℝ, |x| ≤ 1 → r*x ≤ 3/4 := by
    intro x hx
    have h : |r*x| ≤ 3/4 := by
      rw [abs_mul]
      nlinarith [abs_nonneg r]
    exact (abs_le.mp h).2
  unfold pay
  have sq : r*r ≤ 9/16 := by
    rw [abs_le] at hr
    nlinarith
  linarith [bound l hl, bound u hu]

-- The adjacent patches share their crossing contact. For an isolated
-- X founder in a sea of idle patches, there is no own-choice advantage.
noncomputable def mean (n r a c l u : ℝ) :=
  ((2*n-2)*((1+r*r)/2)+(1+r*l)/2+(1+r*u)/2)/(2*n) - c - a/4

theorem founder (n : ℝ) (h : 0 < n) :
    mean n 1 (1/4) (3/16) (1/2) (1/2) -
    mean n (1/2) 0 0 1 (1/2) = (2*n-5)/(16*n) := by
  unfold mean
  field_simp
  ring

theorem group_threshold (n : ℕ) (h : 0 < n) :
    0 < mean n 1 (1/4) (3/16) (1/2) (1/2) -
      mean n (1/2) 0 0 1 (1/2) ↔ 3 ≤ n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast h
  rw [founder n hp, lt_div_iff₀ (by positivity : 0 < 16*(n : ℝ))]
  simp only [zero_mul, sub_pos]
  constructor
  · intro hh
    have : 5 < 2*n := by exact_mod_cast hh
    omega
  · intro hh
    have : 5 < 2*n := by omega
    exact_mod_cast this

-- A productive comparison is a contest across a mixed boundary.
-- p counts X-X edges and k counts X sites. A loss is possible only
-- at an isolated X, while a gain creates a new X-X edge.
def rank (n p k : ℕ) := (n-p)*(n+1)+k

theorem rank_drop (n p k p' k' : ℕ) (hp : p' ≤ n) (hk : k' ≤ n)
    (he : p < p' ∨ (p = p' ∧ k' < k)) :
    rank n p' k' < rank n p k := by
  unfold rank
  rcases he with h | ⟨h, h'⟩
  · have h1 : n-p'+1 ≤ n-p := by omega
    have h2 := Nat.mul_le_mul_right (n+1) h1
    rw [Nat.add_mul, one_mul] at h2
    omega
  · subst p'
    omega

-- Compress any fair order into its cross-boundary events. If the
-- population has already won, the event stream may stutter.
theorem finite_takeover (n : ℕ) (p k : ℕ → ℕ)
    (hp : ∀ i, p i ≤ n) (hk : ∀ i, k i ≤ n)
    (live : 0 < k 0)
    (moves : ∀ i, 0 < k i → k i < n →
        0 < k (i+1) ∧ (p i < p (i+1) ∨ (p i = p (i+1) ∧ k (i+1) < k i))) :
    ∃ i ≤ rank n (p 0) (k 0), k i = n := by
  let R := rank n (p 0) (k 0)
  by_contra! bad
  have inv : ∀ i, i ≤ R+1 → 0 < k i ∧ rank n (p i) (k i)+i ≤ R := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨live, le_rfl⟩
    | succ i ih =>
      intro h
      obtain ⟨alive, prev⟩ := ih (by omega)
      have hne := bad i (show i ≤ R by omega)
      have lt : k i < n := lt_of_le_of_ne (hk i) hne
      obtain ⟨pos, step⟩ := moves i alive lt
      have hd := rank_drop n (p i) (k i) (p (i+1)) (k (i+1)) (hp _) (hk _) step
      exact ⟨pos, by omega⟩
  have impossible := (inv (R+1) le_rfl).2
  omega

-- Arbitrary positive swap price b and boundary fraction h=1/L.
-- The predictor has a neighbouring predictor on its other side.
noncomputable def protectedGap (h b c r a fee u : ℝ) :=
  (1-h)*(1-r*r)/2 + h*(1-r*u)/4 + fee-c + b*(a-1/4)

theorem protected_bound (h r u m : ℝ) (hh : 0 ≤ h) (ht : h ≤ 1)
    (hr : |r| ≤ m) (hu : |u| ≤ 1) :
    (1-h)*(1-m*m)/2+h*(1-m)/4 ≤ (1-h)*(1-r*r)/2+h*(1-r*u)/4 := by
  have hs : r*r ≤ m*m := by
    rw [abs_le] at hr
    nlinarith
  have hru : r*u ≤ m := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    nlinarith [abs_nonneg r]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hs),
    mul_nonneg hh (sub_nonneg.mpr hru)]

theorem protected_raw (h b c r a u : ℝ) (hh : 0 ≤ h) (ht : h ≤ 1)
    (hb : 0 < b) (hc : c+b/4 < 3/8-h/4)
    (hr : |r| ≤ 1/2) (ha : 0 ≤ a) (hu : |u| ≤ 1) :
    0 < protectedGap h b c r a 0 u := by
  unfold protectedGap
  linarith [protected_bound h r u (1/2) hh ht hr hu, mul_nonneg hb.le ha]

theorem protected_partial (h b c r a u : ℝ) (hh : 0 ≤ h) (ht : h ≤ 1)
    (hb : 0 < b) (hp : 0 ≤ c) (hc : c+b/4 < 3/8-h/4)
    (hr : |r| ≤ 3/4) (ha : 1/8 ≤ a) (hu : |u| ≤ 1) :
    0 < protectedGap h b c r a c u := by
  unfold protectedGap
  linarith [protected_bound h r u (3/4) hh ht hr hu,
    mul_le_mul_of_nonneg_left ha hb.le]

theorem protected_parity (h b c r u : ℝ) (hh : 0 ≤ h) (ht : h ≤ 1)
    (hb : 0 < b) (hr : |r| ≤ 1) (hs : r < 1) (hu : |u| ≤ 1) :
    0 < protectedGap h b c r (1/2-r/4) c u := by
  unfold protectedGap
  linarith [protected_bound h r u 1 hh ht hr hu, mul_pos hb (sub_pos.mpr hs)]

theorem sharp_prices (h b c : ℝ) :
    protectedGap h b c (1/2) 0 0 1 = 3/8-h/4-c-b/4 ∧
    protectedGap h b c (-1) (3/4) c (-1) = b/2 := by
  unfold protectedGap
  constructor <;> ring

-- Conditional on the counted one-edit neighbourhoods, neutral fixation
-- with probability 1/n couples two initially indistinguishable programmes.
theorem drift_solution (n a b : ℝ) (hn : 0 < n)
    (ha : (2*n+3)*a = n/2+3*b) (hb : (n+6)*b = 6*a) :
    a = (n+6)/(4*n+30) ∧ b = 6/(4*n+30) := by
  have d : 0 < 4*n+30 := by linarith
  constructor
  · apply (eq_div_iff d.ne').mpr
    apply mul_left_cancel₀ hn.ne'
    linear_combination 2*(n+6)*ha + 6*hb
  · apply (eq_div_iff d.ne').mpr
    apply mul_left_cancel₀ hn.ne'
    linear_combination 12*ha + 2*(2*n+3)*hb

theorem drift_tradeoff (n : ℝ) (hn : 0 < n) :
    0 < 6/(4*n+30) ∧ 6/(4*n+30) < (n+6)/(4*n+30) ∧
    (n+6)/(4*n+30) < 1/4 := by
  have d : 0 < 4*n+30 := by linarith
  refine ⟨by positivity, (div_lt_div_iff_of_pos_right d).mpr ?_, (div_lt_iff₀ d).mpr ?_⟩ <;>
    linarith

end KitPatch
