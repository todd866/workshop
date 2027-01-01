import Mathlib

/-! Scalar calculations for the cylinder in TIDAL_FOLD.md.
The geometric formulas and their interpretation are supplied separately. -/
namespace TidalFold
open Filter Topology
noncomputable section

def lapseSq (t : ℝ) := 1 - 4*t^2
def scalar (t : ℝ) := 4 / (t^2 * lapseSq t ^ 2)
def spanAt (t : ℝ) := 2*t^2

theorem induced (t c s u v : ℝ) (h : c^2 + s^2 = 1) :
    -u^2 + (2*t*c*u - t^2*s*v)^2 + (2*t*s*u + t^2*c*v)^2 =
      -lapseSq t * u^2 + t^4 * v^2 := by
  unfold lapseSq
  linear_combination (4*t^2*u^2 + t^4*v^2) * h

theorem angular_loss (t c s : ℝ) (h : c^2 + s^2 = 1) :
    ((-t^2*s)^2 + (t^2*c)^2 = 0) ↔ t = 0 := by
  have he : (-t^2*s)^2 + (t^2*c)^2 = t^4 := by
    linear_combination t^4 * h
  rw [he]
  simp

theorem proper_accel {t : ℝ} (ht : 0 < lapseSq t) :
    deriv (fun x => 2*x / Real.sqrt (lapseSq x)) t / Real.sqrt (lapseSq t) =
      2 / lapseSq t ^ 2 := by
  have hd : HasDerivAt lapseSq (-8*t) t := by
    unfold lapseSq
    convert (hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id' t).pow 2).const_mul 4) using 1
    ring
  have hm : HasDerivAt (fun x : ℝ => 2*x) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
  have hs := Real.sqrt_pos.2 ht
  change deriv ((fun x : ℝ => 2*x) / (fun x => Real.sqrt (lapseSq x))) t / _ = _
  rw [(hm.div (hd.sqrt ht.ne') hs.ne').deriv]
  field_simp
  simp only [show Real.sqrt (lapseSq t) ^ 4 = lapseSq t ^ 2 by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt ht.le], Real.sq_sqrt ht.le]
  unfold lapseSq
  ring

theorem tradeoff {t : ℝ} (hn : t ≠ 0) (ht : 0 < lapseSq t) :
    scalar t * spanAt t = 8 / lapseSq t ^ 2 := by
  unfold scalar spanAt
  field_simp
  norm_num

theorem combined_limit :
    Tendsto (fun t => scalar t * spanAt t) (𝓝[≠] 0) (𝓝 8) := by
  have h : Tendsto lapseSq (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous lapseSq := by unfold lapseSq; fun_prop
    simpa [lapseSq] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have ht : Tendsto (fun t => 8 / lapseSq t ^ 2) (𝓝[≠] 0) (𝓝 8) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (8 : ℝ))).div (h.pow 2) (by norm_num)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, h.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t hn hp
  exact (tradeoff hn hp).symm

theorem divergence : Tendsto scalar (𝓝[≠] 0) atTop := by
  have hz : Tendsto (fun t : ℝ => t^2 * lapseSq t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t^2 * lapseSq t ^ 2) := by unfold lapseSq; fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hp : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t^2 * lapseSq t ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by norm_num : (-1/2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1/2))] with t hn h
    have hn' : t ≠ 0 := hn
    have ht : 0 < lapseSq t := by
      unfold lapseSq
      nlinarith [mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)]
    positivity
  refine tendsto_atTop.2 fun b => ?_
  have hb : Tendsto (fun t => b * (t^2 * lapseSq t ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hz.const_mul b
  filter_upwards [hp, hb.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 4))] with t hd hm
  exact (le_div_iff₀ hd).mpr (le_of_lt hm)

end
end TidalFold
