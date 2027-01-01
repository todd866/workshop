import Mathlib

namespace KitPilot

-- h = ab, w = h+u matching addresses in one relative parity class.
-- The first comparison is scored before the switch can act.
def follow (h w : ℤ) := w*w + (2*h-w)*(2*h-w-1)
def oppose (h w : ℤ) := w*(2*h-w+1) + (2*h-w)*w

theorem pilot_sum (h u : ℤ) :
    follow h (h+u) + follow h (h-u) = 4*h*h - 2*h + 4*u*u := by
  unfold follow
  ring

theorem contrary_sum (h u : ℤ) :
    oppose h (h+u) + oppose h (h-u) = 4*h*h + 2*h - 4*u*u := by
  unfold oppose
  ring

theorem net_gain (h u : ℝ) (hh : 0 < h) :
    (4*h*h - 2*h + 4*u*u)/(4*h) - h - 1/2 = u^2/h - 1 := by
  field_simp
  ring

theorem stronger (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    x^2/a < (x+2)^2/a := by
  apply (div_lt_div_iff_of_pos_right ha).mpr
  nlinarith

theorem seed (a b : ℝ) (hb : 0 < b) (h : b < a) :
    1 < a * (1/b) := by
  rw [← mul_div_assoc, mul_one, one_lt_div hb]
  exact h

-- Local propagation extends along every directed path, independent of order.
theorem recruited {V : Type} (arc : V → V → Prop) (active : V → Prop)
    (spread : ∀ i j, active i → arc i j → active j)
    {s v : V} (hs : active s) (path : Relation.ReflTransGen arc s v) :
    active v := by
  induction path with
  | refl => exact hs
  | tail _ hij ih => exact spread _ _ ih hij

-- If a minimum-count site has a pending packet, its partner already posted.
theorem ready (a b used : ℕ) (least : a ≤ b) (pending : used < a) :
    used < b := lt_of_lt_of_le pending least

theorem first_bit (first other phase : Bool) :
    ((first ^^ phase) ^^ (other ^^ phase)) = (first ^^ other) := by
  cases first <;> cases other <;> cases phase <;> decide

noncomputable def gap (g c r p : ℝ) :=
  r*((g-c)/2) + (1-r)*((1-p)*(g/2-c) + p*(-c/2))

theorem rare (r : ℝ) : 0 < gap (15/22) (1/2) r 0 ↔ 7/11 < r := by
  unfold gap
  constructor <;> intro h <;> linarith

theorem common (r : ℝ) : 0 < gap (15/22) (1/2) r 1 ↔ 11/15 < r := by
  unfold gap
  constructor <;> intro h <;> linarith

theorem everywhere (p r : ℝ) (hp : p ≤ 1) (hr : r ≤ 1) (h : 11/15 < r) :
    0 < gap (15/22) (1/2) r p := by
  have k := (common r).mpr h
  unfold gap at *
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hr)]

theorem initial_conflict :
    (15:ℝ)/22 - 1/2 = 2/11 ∧ (15:ℝ)/44 - 1/2 = -7/44 := by norm_num

end KitPilot

namespace KitPilot

theorem progress {V : Type} [Fintype V] (adj : V → V → Prop)
    (sent : V → ℕ) (used : V → V → ℕ) (limit : ℕ)
    (valid : ∀ i j, adj i j → used i j ≤ sent i)
    (work : ∃ i, sent i < limit) :
    (∃ i, sent i < limit ∧ ∀ j, adj i j → used i j = sent i) ∨
    (∃ i j, adj i j ∧ used i j < sent i ∧ used i j < sent j) := by
  obtain ⟨v,hv⟩ := work
  obtain ⟨i,_,least⟩ := Finset.exists_min_image Finset.univ sent
    ⟨v, Finset.mem_univ v⟩
  by_cases h : ∀ j, adj i j → used i j = sent i
  · exact Or.inl ⟨i,lt_of_le_of_lt (least v (Finset.mem_univ v)) hv,h⟩
  push Not at h
  obtain ⟨j,hij,hne⟩ := h
  have hp := lt_of_le_of_ne (valid i j hij) hne
  exact Or.inr ⟨i,j,hij,hp,ready _ _ _ (least j (Finset.mem_univ j)) hp⟩

theorem skew (a b used : ℕ) (ha : used ≤ a ∧ a ≤ used+1)
    (hb : used ≤ b ∧ b ≤ used+1) : Nat.dist a b ≤ 1 := by
  unfold Nat.dist
  omega

theorem private_arrival (a b q : ℝ) (h : b < a) (hb : 0 < b) (hq : 1/b ≤ q) :
    0 < a*q - 1 := by
  have hs := seed a b hb h
  have hn : 0 ≤ a := by linarith
  linarith [mul_le_mul_of_nonneg_left hq hn]

end KitPilot

namespace KitPilot

noncomputable def donor (h g r p : ℝ) :=
  h/2 + r*((g-1/2)/2) + (1-r)*(p*((g-1/2)/2) + (1-p)*(g/2-1/2))

noncomputable def free (h g r p : ℝ) := h/2 + (1-r)*p*g/2

theorem differential (h g r p : ℝ) :
    donor h g r p - free h g r p = gap g (1/2) r p := by
  unfold donor free gap
  ring

theorem survive (h g r p : ℝ) (hh : 2 ≤ h) (hg : -(1/2) ≤ g)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (1-3/(2*h))*free h g r p ≤ donor h g r p := by
  obtain ⟨hr0,hr1⟩ := hr
  obtain ⟨hp0,hp1⟩ := hp
  have hs : 0 ≤ 1-3/(2*h) := by
    rw [sub_nonneg, div_le_iff₀ (by linarith)]
    linarith
  have hq : (1-3/(2*h))*(h/2) = h/2-3/4 := by
    have hn : h ≠ 0 := by linarith
    field_simp
    ring
  have hk : 0 ≤ (1-r)*p := by
    exact mul_nonneg (by linarith) hp0
  have hv : (1-r)*p ≤ 1 := by nlinarith
  unfold donor free
  rw [mul_add, hq]
  by_cases hpos : 0 ≤ g
  · have ht : 1-3/(2*h) ≤ 1 := by
      have : 0 ≤ 3/(2*h) := by positivity
      linarith
    have hx := mul_le_mul_of_nonneg_right ht (show 0 ≤ (1-r)*p*g/2 from
      div_nonneg (mul_nonneg hk hpos) (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_right hv hpos]
  · have hx := mul_nonpos_of_nonneg_of_nonpos hs
      (show (1-r)*p*g/2 ≤ 0 from div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hk (by linarith)) (by norm_num))
    nlinarith

theorem after_learning (h p r : ℝ) (hh : 2 ≤ h) (hp : p ≤ 1)
    (hr : r ≤ 1) (hc : 1 < r*(2*h-1)) :
    0 < gap (h-1/2) (1/2) r p := by
  unfold gap
  have aux := mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hp))
    (show 0 ≤ h-1 by linarith)
  linarith

theorem visibility (r p : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hp : p ∈ Set.Ioc (0:ℝ) 1) :
    0 < r*p + (1-r)*(2*p-p^2) := by
  obtain ⟨hr0,hr1⟩ := hr
  obtain ⟨hp0,hp1⟩ := hp
  nlinarith [mul_nonneg (sub_nonneg.mpr hr1)
    (mul_nonneg hp0.le (sub_nonneg.mpr hp1))]

end KitPilot

namespace KitPilot

theorem lower_step (u v p k : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hk : k ≤ 1) (hr : k*v ≤ u) :
    k*p ≤ p*u/(p*u + (1-p)*v) := by
  obtain ⟨hp0,hp1⟩ := hp
  have den : 0 < p*u + (1-p)*v := by
    by_cases h : p = 0
    · simpa [h]
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hp0 (Ne.symm h)) hu)
        (mul_nonneg (sub_nonneg.mpr hp1) hv.le)
  rw [le_div_iff₀ den]
  have aux : k*(p*u+(1-p)*v) ≤ u := by
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hu.le hk) hp0,
      mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hp1)]
  linarith [mul_le_mul_of_nonneg_left aux hp0]

theorem final_margin (h p r : ℝ) (hh : 2 ≤ h) (hp : p ≤ 1) (hr : r ≤ 1) :
    (r*(2*h-1)-1)/4 ≤ gap (h-1/2) (1/2) r p := by
  unfold gap
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hp))
    (show 0 ≤ h-1 by linarith)]

end KitPilot
