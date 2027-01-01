import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Finite-type survival recursions. The ledger, the mark law, independence
and the interpretation as survival probabilities are external inputs. -/
namespace KitHeredity
noncomputable section
variable {ι : Type*} [Fintype ι]

def avg (w x : ι → ℝ) : ℝ := ∑ i, w i * x i

theorem avg_mono {w x y : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, x i ≤ y i) : avg w x ≤ avg w y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

theorem avg_scale (w x : ι → ℝ) (a : ℝ) :
    avg w (fun i => a * x i) = a * avg w x := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem avg_const {w : ι → ℝ} (hw : ∑ i, w i = 1) (a : ℝ) :
    avg w (fun _ => a) = a := by
  unfold avg
  rw [← Finset.sum_mul, hw, one_mul]

def weight (r m : ℝ) := m / (1 - r*m)

theorem avg_sub (w x y : ι → ℝ) :
    avg w (fun i => x i - y i) = avg w x - avg w y := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_add (w x y : ι → ℝ) :
    avg w (fun i => x i + y i) = avg w x + avg w y := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem score_identity {r m : ℝ} (hd : 0 < 1-r*m) :
    (1-r)*((1-r)*weight r m - 1) =
      m - 1 + r*(m-1)^2/(1-r*m) := by
  unfold weight
  field_simp
  ring

-- z is the indicator of a known sterile set, possibly a proper subset.
theorem score_lower {w m z : ι → ℝ} {r : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hr : 0 ≤ r) (hd : ∀ i, 0 < 1-r*m i)
    (hz : ∀ i, z i = 0 ∨ (z i = 1 ∧ m i = 0)) :
    avg w m - 1 + r * avg w z ≤
      (1-r)*((1-r)*avg w (fun i => weight r (m i)) - 1) := by
  have h : avg w (fun i => m i - 1 + r*z i) ≤
      avg w (fun i => (1-r)*((1-r)*weight r (m i) - 1)) := by
    apply avg_mono hw
    intro i
    rw [score_identity (hd i)]
    rcases hz i with h0 | ⟨h1, h0⟩
    · rw [h0, mul_zero]
      exact add_le_add le_rfl (div_nonneg (mul_nonneg hr (sq_nonneg _)) (hd i).le)
    · simp [h1, h0]
  rw [avg_add w (fun i => m i - 1) (fun i => r*z i), avg_sub w m (fun _ => 1),
      avg_const hs, avg_scale w z, avg_scale w (fun i => (1-r)*weight r (m i) - 1),
      avg_sub w (fun i => (1-r)*weight r (m i)) (fun _ => 1), avg_const hs,
      avg_scale w (fun i => weight r (m i))] at h
  exact h

theorem ternary_margin :
    (1:ℝ) < 2*34*33/67^2 + 2*37*35/72^2 + 1/27*(1/72) := by norm_num

def g (m c x : ℝ) := m*x - c*x^2

theorem g_mono {m c x y : ℝ} (hc : 0 ≤ c) (hm : 2*c ≤ m)
    (hx : x ≤ y) (hy : y ≤ 1) : g m c x ≤ g m c y := by
  have h : 0 ≤ m-c*(x+y) := by
    nlinarith [mul_le_mul_of_nonneg_left (show x+y ≤ 2 by linarith) hc]
  unfold g
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) h]

theorem weight_bounds {r m : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/3)
    (hm : 0 ≤ m) (hm' : m ≤ 2) :
    0 ≤ weight r m ∧ weight r m ≤ 6 ∧ m*(r*weight r m + 1) = weight r m := by
  have hd : 1/3 ≤ 1-r*m := by nlinarith
  have hp : 0 < 1-r*m := by linarith
  unfold weight
  refine ⟨div_nonneg hm hp.le, (div_le_iff₀ hp).mpr (by linarith), ?_⟩
  have h := div_mul_cancel₀ m hp.ne'
  linarith

theorem lower_step {m c t h b L : ℝ} (hc : 0 ≤ c) (hm : 2*c ≤ m)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hh' : h ≤ 6) (ht' : 36*t = b-1)
    (hl : m*h = L + m*(b-1)) : t*L ≤ g m c (t*h) := by
  have hsq : h^2 ≤ 36 := by nlinarith
  have hs : c*(t*h^2) ≤ m*(b-1) := by
    apply mul_le_mul (show c ≤ m by linarith) _ (by positivity) (by linarith)
    nlinarith
  unfold g
  nlinarith [mul_le_mul_of_nonneg_left hs ht, congrArg (fun x => t*x) hl]

def response (w m c : ι → ℝ) (r : ℝ) : ℕ → ι → ℝ
  | 0 => fun _ => 1
  | n+1 => fun i => g (m i) (c i) (r * response w m c r n i +
      (1-r) * avg w (response w m c r n))

-- A single positive floor for all depths. No limit theorem is needed.
theorem positive_floor {w m c : ι → ℝ} {r : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hr : 0 ≤ r) (hr' : r ≤ 1/3)
    (hc : ∀ i, 0 ≤ c i) (hm : ∀ i, 2*c i ≤ m i) (hm' : ∀ i, m i ≤ 2)
    (hp : ∀ i, m i - c i ≤ 1)
    (hscore : 1 < (1-r)*avg w (fun i => weight r (m i))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ avg w (response w m c r n) := by
  let L := fun i => weight r (m i)
  let b := (1-r)*avg w L
  let t := (b-1)/36
  have hb : 1 < b := hscore
  have ht : 0 < t := by unfold t; linarith
  have hrc : 0 ≤ 1-r := by linarith
  have hL (i : ι) := weight_bounds hr hr' (show 0 ≤ m i by linarith [hc i, hm i]) (hm' i)
  have hav : avg w L ≤ 6 :=
    (avg_mono hw (fun i => (hL i).2.1)).trans_eq (avg_const hs 6)
  have hav' : 0 < avg w L := by
    by_contra! hn
    exact (not_le.mpr hscore) ((mul_nonpos_of_nonneg_of_nonpos hrc hn).trans zero_le_one)
  have hb' : b ≤ (1-r)*6 := mul_le_mul_of_nonneg_left hav hrc
  have ht' : 36*t = b-1 := by unfold t; ring
  suffices bound : ∀ n i, t*L i ≤ response w m c r n i ∧ response w m c r n i ≤ 1 by
    refine ⟨t*avg w L, mul_pos ht hav', fun n => ?_⟩
    rw [← avg_scale]
    exact avg_mono hw fun i => (bound n i).1
  intro n
  induction n with
  | zero =>
    intro i
    have hli : L i ≤ 6 := (hL i).2.1
    simp only [response, le_refl, and_true]
    nlinarith [mul_le_mul_of_nonneg_left hli ht.le]
  | succ n ih =>
    have low := avg_mono hw (x := fun i => t*L i) (fun i => (ih i).1)
    rw [avg_scale] at low
    have high := avg_mono hw (y := fun _ => 1) (fun i => (ih i).2)
    rw [avg_const hs] at high
    intro i
    let h := r*L i + b
    let y := r*response w m c r n i + (1-r)*avg w (response w m c r n)
    have hy : y ≤ 1 := by
      unfold y
      nlinarith [mul_le_mul_of_nonneg_left (ih i).2 hr, mul_le_mul_of_nonneg_left high hrc]
    have htlow : t*h ≤ y := by
      unfold h y b
      nlinarith [mul_le_mul_of_nonneg_left (ih i).1 hr, mul_le_mul_of_nonneg_left low hrc]
    change t*L i ≤ g (m i) (c i) y ∧ g (m i) (c i) y ≤ 1
    constructor
    · refine le_trans ?_ (g_mono (hc i) (hm i) htlow hy)
      have hlo : 0 ≤ h := add_nonneg (mul_nonneg hr (hL i).1) (by linarith)
      have hhi : h ≤ 6 := by
        unfold h
        linarith [mul_le_mul_of_nonneg_left (show L i ≤ 6 from (hL i).2.1) hr]
      apply lower_step (hc i) (hm i) ht.le hlo hhi ht'
      have hid : m i*(r*L i + 1) = L i := (hL i).2.2
      unfold h
      linarith
    · refine (g_mono (hc i) (hm i) hy le_rfl).trans ?_
      simpa [g] using hp i

theorem three_contacts {w m c z : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hc : ∀ i, 0 ≤ c i) (hm : ∀ i, 2*c i ≤ m i)
    (hm' : ∀ i, m i ≤ 2) (hp : ∀ i, m i - c i ≤ 1)
    (hmean : avg w m = 2*34*33/67^2 + 2*37*35/72^2)
    (hz : ∀ i, z i = 0 ∨ (z i = 1 ∧ m i = 0)) (hzero : 1/72 ≤ avg w z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ avg w (response w m c (1/27) n) := by
  apply positive_floor hw hs (by norm_num) (by norm_num) hc hm hm' hp
  have hd (i : ι) : 0 < 1 - 1/27*m i := by linarith [hm' i]
  have h := score_lower hw hs (by norm_num : (0:ℝ) ≤ 1/27) hd hz
  linarith [ternary_margin]

def potential (w m : ι → ℝ) (r : ℝ) (x : ι → ℝ) :=
  avg w (fun i => x i / (1-r*m i))

theorem potential_drop {w m c : ι → ℝ} {r : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i, 0 < 1-r*m i) (hc : ∀ i, 0 ≤ c i) (n : ℕ) :
    potential w m r (response w m c r (n+1)) ≤
      potential w m r (response w m c r n) -
      (1-(1-r)*avg w (fun i => weight r (m i))) * avg w (response w m c r n) := by
  let x := response w m c r n
  let a := avg w x
  have h : potential w m r (response w m c r (n+1)) ≤
      avg w (fun i => (x i / (1-r*m i) - x i) + ((1-r)*a)*weight r (m i)) := by
    apply avg_mono hw
    intro i
    change g (m i) (c i) (r*x i + (1-r)*a) / (1-r*m i) ≤ _
    calc
      _ ≤ m i*(r*x i + (1-r)*a) / (1-r*m i) :=
        div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg (hc i) (sq_nonneg _))) (hd i).le
      _ = _ := by
        unfold weight
        have hn := (hd i).ne'
        apply (div_eq_iff hn).mpr
        rw [add_mul, sub_mul (x i / (1-r*m i)), div_mul_cancel₀ _ hn,
          mul_assoc ((1-r)*a), div_mul_cancel₀ _ hn]
        ring
  rw [avg_add w (fun i => x i / (1-r*m i) - x i) (fun i => ((1-r)*a)*weight r (m i)),
    avg_sub w (fun i => x i / (1-r*m i)) x, avg_scale w (fun i => weight r (m i))] at h
  refine h.trans_eq ?_
  unfold potential a x
  ring

theorem no_positive_floor {w m c : ι → ℝ} {r : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i, 0 < 1-r*m i) (hc : ∀ i, 0 ≤ c i)
    (hn : ∀ n i, 0 ≤ response w m c r n i)
    (hs : (1-r)*avg w (fun i => weight r (m i)) < 1) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ avg w (response w m c r n) := by
  rintro ⟨δ, hp, h⟩
  let V := fun n => potential w m r (response w m c r n)
  let d := 1-(1-r)*avg w (fun i => weight r (m i))
  have hd' : 0 < d := sub_pos.mpr hs
  have hv (n : ℕ) : V (n+1) ≤ V n - d*δ :=
    (potential_drop hw hd hc n).trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (h n) hd'.le) _)
  have hV (n : ℕ) : V n ≤ V 0 - n*(d*δ) := by
    induction n with
    | zero => simp
    | succ n ih => push_cast; linarith [hv n]
  obtain ⟨n, hn'⟩ := exists_nat_gt (V 0 / (d*δ))
  have h0 : 0 ≤ V n := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (div_nonneg (hn n i) (hd i).le)
  linarith [hV n, (div_lt_iff₀ (mul_pos hd' hp)).mp hn']

theorem lottery (x y : ℝ) : x*(1-y/2) - y*(1-x/2) = x-y := by ring

end
end KitHeredity
