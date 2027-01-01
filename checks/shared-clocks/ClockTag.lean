import Mathlib

/-! Energy degeneracy and signed currents in CLOCK_TAG.md.
The oscillator reduction and analytic series expansion remain inputs. -/
namespace ClockTag
open Filter Topology
noncomputable section

def Independent {ι : Type*} [Fintype ι] (ν : ι → ℝ) :=
  ∀ z : ι → ℤ, (∑ i, (z i : ℝ) * ν i) = 0 → ∀ i, z i = 0

def shift {ι : Type*} [Fintype ι] (ν : ι → ℝ) (z : ι → ℤ) (k : ℤ) :=
  (∑ i, (z i : ℝ) * ν i) + (k:ℝ) * (∑ i, ν i)

theorem full_lock {ι : Type*} [Fintype ι] (ν : ι → ℝ) :
    shift ν (fun _ => 2) (-2) = 0 := by
  simp only [shift, Int.cast_ofNat, Int.cast_neg, ← Finset.mul_sum]
  ring

theorem only_relation {ι : Type*} [Fintype ι] {ν : ι → ℝ}
    (hi : Independent ν) (z : ι → ℤ) (k : ℤ) (h : shift ν z k = 0) :
    ∀ i, z i + k = 0 := by
  apply hi (fun i => z i + k)
  simpa only [Int.cast_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, shift] using h

theorem proper_simple {ι : Type*} [Fintype ι] {ν : ι → ℝ} (hi : Independent ν)
    (z : ι → ℤ) (k : ℤ) (h : shift ν z k = 0) (hp : k = 0 ∨ ∃ i, z i = 0) :
    k = 0 ∧ ∀ i, z i = 0 := by
  have hr := only_relation hi z k h
  have hk : k = 0 := by
    rcases hp with h0|⟨i,h0⟩
    · exact h0
    · simpa only [h0, zero_add] using hr i
  exact ⟨hk, fun i => by simpa only [hk, add_zero] using hr i⟩

theorem commuting_entry {a b : ℝ} {z : ℂ} (hne : a ≠ b)
    (h : (a:ℂ)*z = z*(b:ℂ)) : z = 0 := by
  have h' : (a:ℂ) ≠ (b:ℂ) := by exact_mod_cast hne
  apply (mul_eq_zero.mp (show ((a:ℂ)-b)*z = 0 by rw [sub_mul, h, mul_comm z]; ring)).resolve_left
  exact sub_ne_zero.mpr h'

theorem real_current (a b t : ℝ) : -2 * (((a:ℂ)*t)*b).im = 0 := by simp

def split (f g df dg : ℝ) := f*dg - g*df

theorem quadrature (f g df dg : ℝ) :
    -(((f:ℂ)+Complex.I*g)*(df-Complex.I*dg)).im = split f g df dg := by
  simp [Complex.mul_im, split]
  ring

theorem opposite (f g df dg : ℝ) :
    split f (-g) df (-dg) = -split f g df dg := by unfold split; ring

theorem scaled_split (x f g df dg : ℝ) (k : ℕ) :
    split (x^3*f) (x^k*g) (x^2*df) (x^(k-1)*dg) =
    x^(k+2)*split f g df dg ∨ k = 0 := by
  by_cases hz : k = 0
  · exact Or.inr hz
  left
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
  simp only [Nat.succ_sub_one, split, pow_succ]
  ring

def coeff : ℕ → ℝ
  | 0 => 1
  | m+1 => coeff m / (3*(3*((m:ℝ)+1)-1))

theorem coeff_pos (m : ℕ) : 0 < coeff m := by
  induction m with
  | zero => norm_num [coeff]
  | succ m ih =>
    rw [coeff]
    exact div_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) m])

theorem raising_recursion (m : ℕ) :
    3*((m:ℝ)+1)*(3*((m:ℝ)+1)-1)*coeff (m+1) = ((m:ℝ)+1)*coeff m := by
  rw [coeff]
  have h : (3:ℝ)*(3*((m:ℝ)+1)-1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [← mul_div_assoc, div_eq_iff h]
  ring

theorem first_coeffs : coeff 1 = 1/6 ∧ coeff 2 = 1/90 := by norm_num [coeff]

theorem leading_split (a b : ℝ) (m : ℕ) :
    split a b (3*a) (3*(m:ℝ)*b) = 3*((m:ℝ)-1)*a*b := by
  unfold split
  ring

theorem survives {m : ℕ} (hm : 2 ≤ m) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    split a b (3*a) (3*(m:ℝ)*b) ≠ 0 := by
  rw [leading_split]
  have h : (m:ℝ)-1 ≠ 0 := by
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h) ha) hb

theorem split_limit {ι : Type*} {l : Filter ι} {m : ℕ} {a b : ℝ}
    {f g df dg : ι → ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (hdf : Tendsto df l (𝓝 (3*a))) (hdg : Tendsto dg l (𝓝 (3*(m:ℝ)*b))) :
    Tendsto (fun t => split (f t) (g t) (df t) (dg t)) l (𝓝 (3*((m:ℝ)-1)*a*b)) := by
  rw [← leading_split]
  exact (hf.mul hdg).sub (hg.mul hdf)

theorem triple (a b c : ℝ) :
    split (-c/6) (a*b/90) (3*(-c/6)) (6*(a*b/90)) = -(a*b*c)/180 := by
  unfold split
  ring

theorem current_source (f g df dg h k : ℝ) :
    (df*dg + f*k) - (dg*df + g*h) = f*k-g*h := by ring

theorem error_bound {f g df dg F G D E : ℝ}
    (hf : |f-F| ≤ 1/10^31) (hg : |g-G| ≤ 1/10^31)
    (hd : |df-D| ≤ 1/10^27) (he : |dg-E| ≤ 1/10^27)
    (hF : |F| ≤ 2) (hG : |G| ≤ 2) (hu : |df| ≤ 6) (hv : |dg| ≤ 6) :
    |split f g df dg - split F G D E| ≤ 1/10^26 := by
  have h1 : |(f-F)*dg| ≤ 1/10^31 * 6 := by
    rw [abs_mul]
    exact mul_le_mul hf hv (abs_nonneg _) (by norm_num)
  have h2 : |(g-G)*df| ≤ 1/10^31 * 6 := by
    rw [abs_mul]
    exact mul_le_mul hg hu (abs_nonneg _) (by norm_num)
  have h3 : |F*(dg-E)| ≤ 2*(1/10^27) := by
    rw [abs_mul]
    exact mul_le_mul hF he (abs_nonneg _) (by norm_num)
  have h4 : |G*(df-D)| ≤ 2*(1/10^27) := by
    rw [abs_mul]
    exact mul_le_mul hG hd (abs_nonneg _) (by norm_num)
  rw [abs_le] at h1 h2 h3 h4 ⊢
  unfold split
  constructor <;> linarith

theorem tail_numbers :
    (1/20:ℝ)^25/(1-1/20) ≤ 1/10^31 ∧
    (5:ℝ)*(1/20)^24*25/(1-1/20)^2 ≤ 1/10^27 ∧
    (5:ℝ)/(1-1/20)^2 ≤ 6 := by norm_num

theorem tag_sign {j p : ℝ} (hp : p < -5/10^19) (h : |j-p| ≤ 1/10^26) :
    j < -4/10^19 := by
  rw [abs_le] at h
  linarith

end
end ClockTag

#print axioms ClockTag.full_lock
#print axioms ClockTag.only_relation
#print axioms ClockTag.proper_simple
#print axioms ClockTag.commuting_entry
#print axioms ClockTag.real_current
#print axioms ClockTag.quadrature
#print axioms ClockTag.opposite
#print axioms ClockTag.scaled_split
#print axioms ClockTag.coeff_pos
#print axioms ClockTag.raising_recursion
#print axioms ClockTag.first_coeffs
#print axioms ClockTag.leading_split
#print axioms ClockTag.survives
#print axioms ClockTag.split_limit
#print axioms ClockTag.triple
#print axioms ClockTag.current_source
#print axioms ClockTag.error_bound
#print axioms ClockTag.tail_numbers
#print axioms ClockTag.tag_sign
