import Unification.Signalling.ConventionEntry

/-! Selection on ecological performance alone can recruit a population
of flexible candidates. Odds are learner numbers divided by other numbers. -/
noncomputable section
namespace Unification.Signalling.EcologicalEntry

def share (x : ℝ) := x/(1+x)
def mean (A G x : ℝ) := A + G*share x
def factor (A G c x : ℝ) := (A+G-c*mean A G x)/A
def nextOdds (A G c x : ℝ) := x*factor A G c x

theorem increasingShare {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    share x ≤ share y := by
  unfold share
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem growth {A G c x : ℝ} (ha : 0 < A) :
    1 < factor A G c x ↔ c*mean A G x < G := by
  unfold factor
  rw [lt_div_iff₀ ha]
  constructor <;> intro h <;> linarith

theorem split {A G c x : ℝ} (hx : 0 ≤ x) :
    nextOdds A G c x = ((1-c)*(A+G)*x + c*G*share x)/A := by
  unfold nextOdds factor mean share
  have h : 0 < 1+x := by linarith
  rw [← mul_div_assoc]
  congr 1
  field_simp
  ring

theorem increasing {A G c x y : ℝ} (ha : 0 < A) (hg : 0 ≤ G)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hx : 0 ≤ x) (h : x ≤ y) :
    nextOdds A G c x ≤ nextOdds A G c y := by
  rw [split hx, split (hx.trans h)]
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left h (mul_nonneg (sub_nonneg.mpr hc') (by linarith)))
    (mul_le_mul_of_nonneg_left (increasingShare hx h) (mul_nonneg hc hg))) ha.le

theorem reaches {A G c x z : ℝ} (ha : 0 < A) (hg : 0 ≤ G) (hc : 0 ≤ c)
    (hc' : c ≤ 1) (hx : 0 < x) (hz : x ≤ z) :
    (∃ n : ℕ, z < (nextOdds A G c)^[n] x) ↔ c*mean A G z < G := by
  have hz0 := hx.le.trans hz
  constructor
  · rintro ⟨n,hn⟩
    by_contra h
    have upper : nextOdds A G c z ≤ z := by
      have hh := le_of_not_gt (mt (growth ha).mp h)
      exact mul_le_of_le_one_right hz0 hh
    have bounds : ∀ m : ℕ, 0 ≤ (nextOdds A G c)^[m] x ∧
        (nextOdds A G c)^[m] x ≤ z := by
      intro m
      induction m with
      | zero => exact ⟨hx.le,hz⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨by simpa [nextOdds] using increasing ha hg hc hc' (le_refl 0) ih.1,
          (increasing ha hg hc hc' ih.1 ih.2).trans upper⟩
    exact not_lt_of_ge (bounds n).2 hn
  · intro h
    have one : 1 < factor A G c z := (growth ha).mpr h
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (z/x) one
    by_contra no
    push Not at no
    have lower : ∀ m : ℕ, x * factor A G c z ^ m ≤ (nextOdds A G c)^[m] x := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
        have ht : 0 ≤ factor A G c z := by linarith
        have hu := le_trans (by positivity : 0 ≤ x * factor A G c z ^ m) ih
        apply mul_le_mul ih _ ht hu
        unfold factor mean
        exact div_le_div_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (increasingShare hu (no m)) hg)) hc) _) ha.le
    exact not_lt_of_ge ((lower n).trans (no n)) ((div_lt_iff₀' hx).mp hn)

/-- Novel ecological tasks with full and count-only accuracies 1 and 11/16.
The fraction of flexible individuals then enters the courtship inequality. -/
theorem recruit (x c : ℝ) (hx : 0 < x) (hz : x ≤ 125/23)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    (∃ n : ℕ, DisplayOrder.score (4/5) (3/5) 0 1 <
      share ((nextOdds (11/16) (5/16) c)^[n] x) * (4/5) *
        DisplayOrder.score (4/5) (3/5) 0 3) ↔ c < 740/2253 := by
  have pos : ∀ n : ℕ, 0 ≤ (nextOdds (11/16) (5/16) c)^[n] x := by
    intro n
    induction n with
    | zero => exact hx.le
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      simpa [nextOdds] using increasing (A:=11/16) (G:=5/16)
        (by norm_num) (by norm_num) hc hc' (le_refl 0) ih
  rw [← show c * mean (11/16) (5/16) (125/23) < 5/16 ↔ c < 740/2253 by
        norm_num [mean, share]; constructor <;> intro h <;> linarith,
      ← reaches (by norm_num) (by norm_num) hc hc' hx hz]
  apply exists_congr
  intro n
  rw [ConventionEntry.readiness,share, lt_div_iff₀ (by linarith [pos n])]
  constructor <;> intro h <;> linarith

#print axioms increasingShare
#print axioms growth
#print axioms split
#print axioms increasing
#print axioms reaches
#print axioms recruit
end Unification.Signalling.EcologicalEntry
