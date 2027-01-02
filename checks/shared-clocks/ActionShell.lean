import ActionPeriod

namespace ActionShell
open ActionPeriod

-- G = c = 1. R is areal radius, N is lapse, M exterior mass,
-- U proper shell energy. Outward static shell with flat interior.
structure Shell (R N M U : ℝ) : Prop where
  radius : 0 < R
  lapse : 0 < N
  outer : N < 1
  exterior : 2*M = R*(1-N^2)
  junction : U = R*(1-N)

variable {R N M U : ℝ}

theorem properGap (s : Shell R N M U) :
    R/N - 4*U = R/N*(2*N-1)^2 := by
  have h := s.lapse
  rw [s.junction]
  field_simp
  ring

theorem admGap (s : Shell R N M U) (a : ℝ) (ha : a^2 = 3) :
    R/N - 3*a*M = R/(2*N)*(a*N-1)^2*(a*N+2) := by
  have h := s.lapse
  rw [show M = R*(1-N^2)/2 by linarith [s.exterior]]
  field_simp
  linear_combination -R*N^2*(a*N)*ha

theorem properMin (s : Shell R N M U) :
    4*U ≤ R/N ∧ (R/N = 4*U ↔ N = 1/2) := by
  have hp := div_pos s.radius s.lapse
  have h := properGap s
  constructor
  · exact sub_nonneg.mp (h.symm ▸ mul_nonneg hp.le (sq_nonneg _))
  · rw [← sub_eq_zero, h, mul_eq_zero, or_iff_right hp.ne', sq_eq_zero_iff]
    constructor <;> intro e <;> linarith

theorem admMin (s : Shell R N M U) (a : ℝ) (hp : 0 < a) (ha : a^2 = 3) :
    3*a*M ≤ R/N ∧ (R/N = 3*a*M ↔ R = 3*M) := by
  have hr := s.radius
  have hn := s.lapse
  have h := admGap s a ha
  have hz : 0 < R/(2*N) := by positivity
  have ht : 0 < a*N+2 := by positivity
  constructor
  · rw [← sub_nonneg, h]; positivity
  · rw [← sub_eq_zero, h, mul_eq_zero, or_iff_left ht.ne', mul_eq_zero,
      or_iff_right hz.ne', sq_eq_zero_iff]
    have link : R*(a*N-1)*(a*N+1) = 2*(R-3*M) := by
      linear_combination R*N^2*ha + 3*s.exterior
    constructor
    · intro e
      rw [e] at link
      linarith
    · intro e
      rw [e, sub_self, mul_zero] at link
      have hz' : 0 < a*N+1 := by positivity
      rw [← e] at link
      exact (mul_eq_zero.mp ((mul_eq_zero.mp link).resolve_right hz'.ne')).resolve_left hr.ne'

theorem funded {m E w L : ℝ} {n : ℕ} (s : Shell R N M U)
    (hm : 0 < m) (he : 0 < E) (hw : 0 < w) (hl : 0 < L) (hn : 0 < (n:ℝ))
    (crossing : w*R ≤ N)
    (live : 0 < credit m E w (L/E) n) :
    L*(R/N) < selected m n E w := by
  apply lt_of_le_of_lt _ (fundedFloor m E w L n hm he hw hl hn live)
  field_simp [s.lapse]
  nlinarith

theorem scale (s : Shell R N M U) (c : ℝ) (hc : 0 < c) :
    Shell (c*R) N (c*M) (c*U) := by
  refine ⟨mul_pos hc s.radius,s.lapse,s.outer,?_,?_⟩
  · linear_combination c*s.exterior
  · rw [s.junction]; ring

theorem similarity (m E w L c : ℝ) (he : 0 < E) (hw : 0 < w) (hc : 0 < c) (n : ℕ) :
    credit m (c*E) (w/c) (c*L/(c*E)) n = credit m E w (L/E) n ∧
    selected m n (c*E) (w/c) = c^2 * selected m n E w ∧
    w/c*(c*R) = w*R := by
  rw [schedule _ _ _ _ _ (by positivity) (by positivity),
    schedule _ _ _ _ _ he hw, mul_div_mul_left _ _ hc.ne', factor, factor]
  refine ⟨rfl, ?_, ?_⟩ <;> field_simp

theorem properRadius (s : Shell R N M U) (h : N = 1/2) :
    3*R = 8*M := by
  have he := s.exterior
  rw [h] at he
  linarith

theorem localFee (s : Shell R N M U) (L : ℝ) : (N*L)*(R/N) = L*R := by
  have hn := s.lapse
  field_simp

-- Score per time at infinity with ten response intervals per season.
noncomputable def rate (E w : ℝ) (n : ℕ) :=
  credit 10 E w (12/25) n * w / 10

theorem fiveRate (E w : ℝ) (he : 0 < E) (hw : 0 < w) :
    rate E w 5 = 7/25*w := by
  unfold rate
  rw [schedule _ _ _ _ _ he hw]
  norm_num [ActionBudget.score, ActionResponse.gain]
  ring

theorem joint (s : Shell R N M U) (E w D : ℝ) (he : 0 < E) (hw : 0 < w)
    (hd : 0 < D) (gap : D ≤ R/N) (crossing : w*R ≤ N) (n : ℕ) :
    rate E w n ≤ 7/25/D ∧
    (rate E w n = 7/25/D ↔ n = 5 ∧ w*R = N ∧ D = R/N) := by
  have hn := s.lapse
  have hr := s.radius
  have lower : w*(R/N) ≤ 1 := by field_simp; exact crossing
  have le : w*D ≤ 1 := (mul_le_mul_of_nonneg_left gap hw.le).trans lower
  have top : rate E w 5 ≤ 7/25/D := by
    rw [fiveRate E w he hw, le_div_iff₀ hd]
    linarith
  by_cases eq : n = 5
  · subst n
    refine ⟨top, ?_⟩
    rw [fiveRate E w he hw, eq_div_iff hd.ne']
    constructor
    · intro h
      have k : D = R/N := by nlinarith
      refine ⟨rfl, ?_, k⟩
      rw [k] at h
      field_simp at h
      linarith
    · rintro ⟨_, e, rfl⟩
      field_simp
      linarith
  · have strict : rate E w n < rate E w 5 :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (five E w he hw n eq) hw)
        (by norm_num : (0:ℝ) < 10)
    exact ⟨strict.le.trans top, iff_of_false (strict.trans_le top).ne (fun h => eq h.1)⟩

-- Area scaling for an externally supplied fraction of the exterior mass.
theorem areaRatio (s : Shell R N M U) (f w : ℝ) (h : R = 3*M)
    (fast : w*R = N) :
    selected 10 5 (f*M) w / R^2 = 2*f*N := by
  have hr := s.radius
  have hn := s.lapse
  have hw : 0 < w := pos_of_mul_pos_left (fast.symm ▸ hn) hr.le
  have hs : 3*N^2 = 1 := by
    apply mul_left_cancel₀ hr.ne'
    nlinarith [s.exterior]
  rw [factor]
  field_simp
  rw [mul_comm w R] at fast
  linear_combination -100*f*h/3 - 100*f*R*hs/3 - 100*f*R*N*fast
end ActionShell
