import Mathlib

/- Scalar certificates for CLOCK_RAY_ORBIT.md. The probability hypotheses,
   support arguments and Fourier integrals are justified in the note. -/
namespace RayOrbit
open Finset

noncomputable def utility (x : ℝ) := x-x^2/2
noncomputable def target : ℝ := 919359/2621440
noncomputable def moment (x b z : ℝ) :=
  utility (b/4096) + (4096-b)*(x-b)/4096^2 - z/(2*4096^2)
noncomputable def work (a t s u : ℝ) :=
  (moment (216+192*a+32*t) 248 s + 4*moment (2496-512*a/3) 2496 u)/5

theorem center (x b : ℝ) :
    utility (x/4096) = moment x b ((x-b)^2) := by
  unfold moment utility
  ring

theorem loss (a t s u : ℝ) :
    15*4096^2*(target-work a t s u) =
    1060352*a + 369408*(1-t) + 3*s/2 + 6*u := by
  unfold target work moment utility
  ring

theorem parallelSquare (x : ℝ) :
    (512*Real.cos x + 32*Real.cos (2*x))^2 =
      131584 + 16384*Real.cos x + 131072*Real.cos (2*x) +
      16384*Real.cos (3*x) + 512*Real.cos (4*x) := by
  rw [show 4*x=2*(2*x) by ring, Real.cos_two_mul (2*x),
      Real.cos_two_mul, Real.cos_three_mul]
  ring

theorem floorCost {p a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    131584*p^2 ≤ p^2*(131584+16384*a+131072*b+16384*c+512*d) := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg p)

theorem oneMiddle {a b c : ℝ} (h : a+c = 2*b) (k : b+c = 2*a) :
    a=b ∧ b=c := by constructor <;> linarith

theorem massBound {p x y z t m : ℝ} (hp : 0 ≤ p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hm : x ≤ m ∧ y ≤ m ∧ z ≤ m)
    (hs : x+y+z ≤ 1-p) (ht : t ≤ (p+x)^2+(p+y)^2+(p+z)^2) :
    t ≤ 1+2*p^2-(1-p)*(1-p-m) := by
  have a := mul_le_mul_of_nonneg_right hm.1 hx
  have b := mul_le_mul_of_nonneg_right hm.2.1 hy
  have c := mul_le_mul_of_nonneg_right hm.2.2 hz
  have d := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*p+m by linarith)
  linarith

theorem budget {a t s u p m : ℝ}
    (hu : 131584*p^2 ≤ u) (ht : t ≤ 1+2*p^2-(1-p)*(1-p-m)) :
    1060352*a + 50688*p^2 + 369408*(1-p)*(1-p-m) + 3*s/2 ≤
    15*4096^2*(target-work a t s u) := by
  rw [loss]
  linarith

theorem optimal {a t s u p m : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hu : 131584*p^2 ≤ u) (ht : t ≤ 1+2*p^2-(1-p)*(1-p-m))
    (hp : p ≤ 1) (hm : m ≤ 1-p) :
    work a t s u ≤ target ∧
    (work a t s u = target → p=0 ∧ m=1 ∧ a=0 ∧ t=1 ∧ s=0 ∧ u=0) := by
  have h := budget (a:=a) (s:=s) hu ht
  have hq := sq_nonneg p
  have hgap := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hm)
  constructor
  · linarith
  intro he
  have h₀ : p=0 := by nlinarith
  subst p
  have h₁ : m=1 := by linarith
  have hl := loss a t s u
  rw [h₁] at ht
  exact ⟨rfl, h₁, by linarith, by linarith, by linarith, by linarith⟩

theorem noMiddle {a s u : ℝ} (ha : 0 ≤ a) (hs : 32^2 - 2*32*192*a ≤ s) (hu : 0 ≤ u) :
    work a 0 s u ≤ 183099/524288 := by
  unfold work moment utility
  linarith

theorem opposite {l r x y : ℝ} (hl : 1/2 ≤ l) (hr : r ≤ 1)
    (hx : 0 ≤ x) (hy : y ≤ 1) : r+y < 7*(l+x) := by linarith

theorem locked (a b m u v : ℝ) (h : (u+v)*m = a*u+b*v) :
    (b-m)*v=(m-a)*u := by linarith

theorem between {a b m u v : ℝ} (h : (b-m)*v=(m-a)*u) (hu : 0 < u)
    (hv : 0 < v) (hab : a < b) : a < m ∧ m < b := by
  constructor
  · by_contra! hle
    have hp := mul_pos (sub_pos.mpr (lt_of_le_of_lt hle hab)) hv
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hle) hu.le)) (h ▸ hp)
  · by_contra! hle
    have hp := mul_pos (sub_pos.mpr (lt_of_lt_of_le hab hle)) hu
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hle) hv.le)) (h.symm ▸ hp)

noncomputable def normSq (x : ℝ) := 5*x^2+6*x+3

theorem energy (x : ℝ) : normSq x = 1+(1+x)^2+(1+2*x)^2 := by
  unfold normSq
  ring

theorem upper {a b m u v : ℝ} (h : (b-m)*v=(m-a)*u)
    (hb : 0 ≤ b) (hm : 0 ≤ m) (hl : m ≤ b) (hv : 0 < v)
    (he : normSq b*v^2=1) : 5*((m-a)*u)^2 < 1 := by
  have hk : 5*(b*v)^2 < 1 := by
    unfold normSq at he
    nlinarith [mul_nonneg hb (sq_nonneg v)]
  have hn := mul_nonneg (sub_nonneg.mpr hl) hv.le
  rw [← h]
  nlinarith [mul_nonneg hm hv.le]

theorem squareLock {a b m u v : ℝ} (h : (b-m)*v=(m-a)*u)
    (hu : normSq a*u^2=1) (hv : normSq b*v^2=1) :
    normSq a*(b-m)^2=normSq b*(m-a)^2 := by
  calc
    _ = normSq a * normSq b * ((b-m)*v)^2 := by
      linear_combination -normSq a*(b-m)^2 * hv
    _ = _ := by
      rw [h]
      linear_combination normSq b*(m-a)^2 * hu

theorem factor (a b m : ℝ) :
    normSq a*(b-m)^2 - normSq b*(m-a)^2 =
    (b-a)*((normSq a-5*(m-a)^2)*b -
      (2*m*normSq a-a*normSq a+(5*a+6)*(m-a)^2)) := by
  unfold normSq
  ring

theorem commonMultiple {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (h : ∀ i ∈ s, ∃ n k : ℕ, 0 < n ∧ n*v i = (k:ℝ)) :
    ∃ d : ℕ, 0 < d ∧ ∀ i ∈ s, ∃ j : ℕ, d*v i = (j:ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨n,k,hn,hk⟩ := h a (by simp)
    obtain ⟨d,hd,hrest⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    refine ⟨n*d, Nat.mul_pos hn hd, ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · refine ⟨d*k, ?_⟩
      push_cast
      rw [← hk]
      ring
    · obtain ⟨j,hj⟩ := hrest i hi
      refine ⟨n*j, ?_⟩
      push_cast
      rw [← hj]
      ring

theorem uniquePartner {a b c m : ℝ} (ha : a < b) (hc : a < c)
    (h : normSq a*(b-m)^2=normSq b*(m-a)^2)
    (k : normSq a*(c-m)^2=normSq c*(m-a)^2) (hd : 5*(m-a)^2 < normSq a) :
    b = c := by
  have f := factor a b m
  have g := factor a c m
  rw [h, sub_self, eq_comm, mul_eq_zero] at f
  rw [k, sub_self, eq_comm, mul_eq_zero] at g
  have h₁ := f.resolve_left (sub_ne_zero.mpr ha.ne')
  have h₂ := g.resolve_left (sub_ne_zero.mpr hc.ne')
  apply mul_left_cancel₀ (sub_ne_zero.mpr hd.ne')
  exact (sub_eq_zero.mp h₁).trans (sub_eq_zero.mp h₂).symm

theorem stepBound {a m u : ℝ} (hu : normSq a*u^2=1)
    (h : 5*((m-a)*u)^2 < 1) : 5*(m-a)^2 < normSq a := by
  by_contra! hh
  linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg u)]

theorem lowest {b m : ℤ} (hb : 3 < b) (hm : 3 < m)
    (hs : 5*(m-3)^2 < 66)
    (h : 66*(b-m)^2 = (5*b^2+6*b+3)*(m-3)^2) : False := by
  have hx : m ≤ 6 := by nlinarith
  have hr : (b-3)*((66-5*(m-3)^2)*b-(2*m*66-3*66+21*(m-3)^2))=0 := by
    linear_combination h
  have he := (mul_eq_zero.mp hr).resolve_left (by omega)
  interval_cases m <;> norm_num at he <;> omega

noncomputable def fit (m h z : ℝ) := 29295584 + 124160*m*z - 256*h*(2*z^2-1)

theorem kernel (z : ℝ) :
    (utility ((216+32*z)/4096) + 4*utility (2496/4096))/5 =
    fit 1 1 z / 83886080 := by
  unfold utility fit
  ring

theorem slope {m h z w : ℝ} (hh : |h| ≤ m)
    (hz : |z| ≤ 1) (hw : |w| ≤ 1) (ho : w ≤ z) :
    123136*m*(z-w) ≤ fit m h z - fit m h w := by
  have hbound : h*(z+w) ≤ m*2 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul hh (by linarith [abs_add_le z w]) (abs_nonneg _) (by linarith [abs_nonneg h])
  unfold fit
  linarith [mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr ho)]

theorem productOrder {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c)
    (hcd : c ≤ d) : a*c ≤ b*d := mul_le_mul hab hcd hc (ha.trans hab)

theorem capRatio {f g gap : ℝ} (hg : 0 < g) (hu : g ≤ 30000000)
    (hd : 0 ≤ gap) (hf : f+gap ≤ g) :
    f/g ≤ 1 - gap/30000000 := by
  rw [div_le_iff₀ hg]
  linarith [mul_le_mul_of_nonneg_left hu hd]

theorem gain {p a x y : ℝ} (h : x ≤ p*y)
    (ha : 0 ≤ a) : a*x ≤ p*(a*y) := by
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h ha

theorem growth {e : ℝ} (he : 0 < e) :
    (e*29295584 + 124160*e/2) / (29295584 + 124160*e^2) > e ↔
    e^2 < 1/2 := by
  rw [gt_iff_lt, lt_div_iff₀ (by positivity)]
  constructor
  · intro h
    apply lt_of_mul_lt_mul_left _ he.le
    linarith
  · intro h
    linarith [mul_lt_mul_of_pos_left h he]

end RayOrbit
