import ActionRelay
import ActionBudget

namespace ActionFusion
open ActionRadar ActionRelay

-- Generator on the isolated |20>, |01> port, using a phase convention
-- in which the infinitesimal rotation is real and skew-symmetric.
noncomputable def gen (g : ℝ) (p : ℂ × ℂ) : ℂ × ℂ := (-g*p.2,g*p.1)
noncomputable def diag (a b : ℝ) (p : ℂ × ℂ) : ℂ × ℂ := (a*p.1,b*p.2)
def conserved (g a b : ℝ) := ∀ p, gen g (diag a b p) = diag a b (gen g p)

theorem resonance (g a b : ℝ) (hg : g ≠ 0) : conserved g a b ↔ a = b := by
  constructor
  · intro h
    have t := congrArg Prod.snd (h (1,0))
    simp [gen, diag] at t
    have e : (a:ℂ) = b := mul_left_cancel₀ (by exact_mod_cast hg : (g:ℂ) ≠ 0)
      (t.trans (mul_comm _ _))
    exact_mod_cast e
  · rintro rfl p
    simp only [gen, diag, Prod.mk.injEq]
    constructor <;> ring

theorem shared (g N M u v E F : ℝ) (hg : g ≠ 0)
    (_hn : 0 < N) (hm : 0 < M) (hu : 0 < u) (hv : 0 < v)
    (h : conserved g (2*N*u) (M*v)) (e : conserved g (2*N*E) (M*F)) :
    E/u = F/v := by
  have f := (resonance _ _ _ hg).mp h
  have d := (resonance _ _ _ hg).mp e
  rw [div_eq_div_iff hu.ne' hv.ne']
  apply mul_left_cancel₀ (show M ≠ 0 from hm.ne')
  linear_combination u*d - E*f

noncomputable def rotate (a : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (Real.cos a*p.1-Real.sin a*p.2,Real.sin a*p.1+Real.cos a*p.2)

theorem compose (a b : ℝ) (p : ℂ × ℂ) :
    rotate a (rotate b p) = rotate (a+b) p := by
  unfold rotate
  rw [Real.sin_add,Real.cos_add]
  push_cast
  apply Prod.ext <;> ring

theorem undo (a : ℝ) (p : ℂ × ℂ) : rotate (-a) (rotate a p) = p := by
  rw [compose]
  simp [rotate]

theorem norm (a : ℝ) (p : ℂ × ℂ) :
    Complex.normSq (rotate a p).1 + Complex.normSq (rotate a p).2 =
      Complex.normSq p.1 + Complex.normSq p.2 := by
  simp only [rotate, Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (p.1.re^2+p.1.im^2+p.2.re^2+p.2.im^2) * Real.sin_sq_add_cos_sq a

theorem evolution (g t : ℝ) :
    HasDerivAt (fun s => Real.cos (g*s)) (-g*Real.sin (g*t)) t ∧
    HasDerivAt (fun s => Real.sin (g*s)) (g*Real.cos (g*t)) t := by
  have h := (hasDerivAt_id' t).const_mul g
  constructor
  · simpa [mul_comm] using h.cos
  · simpa [mul_comm] using h.sin

noncomputable def peak (g : ℝ) := Real.pi/(2*g)

theorem transfer (g : ℝ) (hg : 0 < g) :
    rotate (g*peak g) (1,0) = (0,1) := by
  rw [show g*peak g = Real.pi/2 by unfold peak; field_simp]
  simp [rotate]

theorem early (g t : ℝ) (hg : 0 < g) (ht : 0 < t) (he : t < peak g) :
    0 < Real.sin (g*t)^2 ∧ Real.sin (g*t)^2 < 1 := by
  have h := (lt_div_iff₀ (show 0 < 2*g by positivity)).mp he
  have hp : 0 < g*t := mul_pos hg ht
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo (show g*t ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2)
    from ⟨by linarith, by linarith⟩)
  exact ⟨by positivity, by nlinarith [Real.sin_sq_add_cos_sq (g*t)]⟩

theorem delayFromPeak (q k : ℝ) (hq : 0 < q) (hk : 0 < k) :
    peak (k*q) = delay (Real.pi/(3*k)) (1/q) (1/(2*q)) := by
  unfold peak delay
  field_simp
  ring

-- A common change of rate preserves both conservation tests and every
-- energy-only budget, even when an irreversible fee is paid at each reset.
theorem rescale (g N M u v E F B L c : ℝ) (n : ℕ) (hg : g ≠ 0)
    (hc : 1 < c) (hu : 0 < u) (hp : 0 < E)
    (h : conserved g (2*N*u) (M*v)) (e : conserved g (2*N*E) (M*F))
    (budget : n*(2*N*E+L) ≤ B) :
    conserved (c*g) (2*N*(c*u)) (M*(c*v)) ∧
    conserved (c*g) (2*N*E) (M*F) ∧
    n*(M*F+L) ≤ B ∧ E/(c*u) < E/u ∧ peak (c*g) = peak g / c := by
  have hc0 : 0 < c := by linarith
  have hg' := mul_ne_zero hc0.ne' hg
  have eq := (resonance _ _ _ hg).mp e
  refine ⟨(resonance _ _ _ hg').mpr ?_, (resonance _ _ _ hg').mpr eq,
    by rwa [← eq], div_lt_div_of_pos_left hp hu (by nlinarith), ?_⟩
  · linear_combination c * (resonance _ _ _ hg).mp h
  · unfold peak
    field_simp

theorem metric (X Y : ℕ → ℝ) (k : ℝ) (hk : 0 < k)
    (hy : ∀ i, 0 < Y i) (h : ∀ i, Y i = 2*Y (i+1))
    (step : ∀ i, X (i+1) = X i + peak (k*(1/Y i))) :
    ∃ f : ℝ → ℝ, (∀ n, f (X n) = Y n) ∧
        (∀ x, scalar f x = -2*(k/Real.pi)^2) := by
  have he : ∀ i, X (i+1) = X i + delay (Real.pi/(3*k)) (Y i) (Y (i+1)) := by
    intro i
    have hp := hy i
    rw [step, delayFromPeak _ _ (by positivity) hk, one_div_one_div]
    have ht : 1/(2*(1/Y i)) = Y (i+1) := by
      field_simp
      linarith [h i]
    rw [ht]
  rw [show -2*(k/Real.pi)^2 = -2/(9*(Real.pi/(3*k))^2) by field_simp; ring]
  exact interpolate X Y _ (by positivity) h he

-- Peak readout with the reset paid from the transferred energy.
noncomputable def credit (B E L g : ℝ) :=
  ActionBudget.score ⌊B/E⌋₊ E (Real.sin (g*peak g)^2) L

theorem funded (B E L g : ℝ) (hg : 0 < g) :
    credit B E L g = ActionBudget.score ⌊B/E⌋₊ E 1 L := by
  unfold credit
  rw [show g*peak g = Real.pi/2 by unfold peak; field_simp, Real.sin_pi_div_two, one_pow]

-- Group lottery, followed by a member lottery in the chosen group.
noncomputable def draws {G I : Type} [Fintype G] [Fintype I]
    (w : G → I → ℝ) (a : G) (b : I) :=
  ((∑ j, w a j)/(∑ i, ∑ j, w i j), w a b/(∑ j, w a j))

theorem sameDraws {G I : Type} [Fintype G] [Fintype I]
    (B L c : ℝ) (E g : G → I → ℝ) (hc : 0 < c) (hg : ∀ i j, 0 < g i j) :
    draws (fun i j => credit B (E i j) L (c*g i j)) =
    draws (fun i j => credit B (E i j) L (g i j)) := by
  exact congrArg (draws (G := G) (I := I)) (funext fun i => funext fun j =>
    (funded B (E i j) L _ (mul_pos hc (hg i j))).trans
      (funded B (E i j) L _ (hg i j)).symm)
end ActionFusion
