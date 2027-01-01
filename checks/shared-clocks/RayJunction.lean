import Mathlib

/- Real algebra and finite counting for CLOCK_RAY_JUNCTION.md.
   The scattering, contact estimates and asymptotics are written arguments. -/
namespace RayJunction
noncomputable section
open Finset

def port (a b c d : ℝ) : ℝ := (-a+b+c+d)/2

theorem reversible (a b c d : ℝ) :
    port (port a b c d) (port b a c d) (port c a b d) (port d a b c) = a := by
  unfold port
  ring

theorem lossless (a b c d : ℝ) :
    (port a b c d)^2+(port b a c d)^2+(port c a b d)^2+(port d a b c)^2 =
    a^2+b^2+c^2+d^2 := by
  unfold port
  ring

theorem focus (a : ℝ) :
    port (-a) a a a = 2*a ∧ port a (-a) a a = 0 := by
  unfold port
  constructor <;> ring

theorem balanced (a : ℝ) :
    port a a a a = a ∧ port a a (-a) (-a) = -a := by
  unfold port
  constructor <;> ring

theorem orthogonalEdge (a b c d u v w z : ℝ) :
    (u-port a b c d)^2+(v-port b a c d)^2+
    (w-port c a b d)^2+(z-port d a b c)^2 =
    (port u v w z-a)^2+(port v u w z-b)^2+
    (port w u v z-c)^2+(port z u v w-d)^2 := by
  unfold port
  ring

variable {ι : Type} [Fintype ι]

def unitRow (u : ι → ℝ) : Prop := ∑ i, (u i)^2 = 1
def hit (δ : ℝ) (u s : ι → ℝ) : Prop := 1 < (1+δ)*(∑ i, u i*s i)
def vertex (v : ℝ) (s : ι → ℝ) : Prop :=
  unitRow s ∧ ∀ i, s i = v ∨ s i = -v

theorem distance (u s : ι → ℝ) (hu : unitRow u) (hs : unitRow s) :
    (∑ i, (u i-s i)^2) = 2-2*∑ i, u i*s i := by
  unfold unitRow at hu hs
  simp_rw [show ∀ a b : ℝ, (a-b)^2 = a^2+b^2-2*(a*b) by intros; ring]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hu, hs]
  ring

theorem cap (δ : ℝ) (u s : ι → ℝ) (hu : unitRow u) (hs : unitRow s) :
    hit δ u s ↔ (1+δ)*(∑ i, (u i-s i)^2) < 2*δ := by
  rw [distance u s hu hs]
  unfold hit
  constructor <;> intro h <;> linarith

theorem coordinate (δ v : ℝ) (u s : ι → ℝ) (hu : unitRow u) (hs : vertex v s)
    (hd : 0 ≤ δ) (ht : 2*δ ≤ (1+δ)*v^2) (h : hit δ u s) (i : ι) :
    (u i-s i)^2 < v^2 := by
  have h1 := (cap δ u s hu hs.1).mp h
  have h2 : (u i-s i)^2 ≤ ∑ j, (u j-s j)^2 :=
    single_le_sum (f := fun j => (u j-s j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
  exact lt_of_mul_lt_mul_left
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1+δ))
      (h1.trans_le ht)) (by linarith)

theorem uniqueWord (δ v : ℝ) (u s t : ι → ℝ) (hu : unitRow u)
    (hs : vertex v s) (ht : vertex v t) (hd : 0 ≤ δ)
    (he : 2*δ ≤ (1+δ)*v^2) (a : hit δ u s) (b : hit δ u t) : s = t := by
  funext i
  have ha := coordinate δ v u s hu hs hd he a i
  have hb := coordinate δ v u t hu ht hd he b i
  rcases hs.2 i with h|h <;> rcases ht.2 i with k|k <;>
    rw [h] at ha ⊢ <;> rw [k] at hb ⊢ <;> nlinarith [sq_nonneg (u i)]

theorem countBound {κ : Type} [Fintype κ] (δ v : ℝ) (rows : κ → ι → ℝ)
    (hu : ∀ j, unitRow (rows j)) (hd : 0 ≤ δ) (he : 2*δ ≤ (1+δ)*v^2)
    (S : Finset (ι → ℝ)) (hs : ∀ s ∈ S, vertex v s)
    (hw : ∀ s ∈ S, ∃ j, hit δ (rows j) s) : S.card ≤ Fintype.card κ := by
  classical
  have H : ∀ s : ↥S, ∃ j, hit δ (rows j) s.val := fun s => hw s.val s.property
  choose J hJ using H
  have h : Function.Injective J := by
    intro s t hst
    have hh := hJ s
    rw [hst] at hh
    exact Subtype.ext (uniqueWord δ v (rows (J t)) s.val t.val (hu (J t))
      (hs s.val s.property) (hs t.val t.property) hd he hh (hJ t))
  simpa using Fintype.card_le_of_injective J h

theorem attained {κ : Type} (δ : ℝ) (rows : κ → ι → ℝ)
    (hu : ∀ j, unitRow (rows j)) (hd : 0 < δ) (j : κ) : hit δ (rows j) (rows j) := by
  unfold hit
  simp_rw [← sq]
  rw [show ∑ i, rows j i ^ 2 = 1 from hu j]
  linarith

theorem sincGap (s : ℝ) (hl : 3/8 ≤ s) (hu : s ≤ 10/9) :
    1-s^2/6+s^4/120 < 49/50 := by
  nlinarith [mul_le_mul_of_nonneg_left
    (show s^2 ≤ (10/9)^2 by nlinarith) (sq_nonneg s)]

theorem wrongPhase (δ n : ℝ) (hn : 0 < n) (hu : n ≤ 16)
    (hd : 0 ≤ δ) (ht : δ ≤ 1/10000) :
    (1+δ)*(1-3/1000/n) < 1 := by
  field_simp
  nlinarith

theorem miss (δ n : ℝ) (hn : 0 < n) (hu : n ≤ 16)
    (hd : 0 ≤ δ) (ht : δ ≤ 1/10000) :
    (1+δ)*(1-3/200/n) < 1 := by
  field_simp
  nlinarith

theorem contactWindow (δ n z : ℝ) (hn : 0 < n) (hu : n ≤ 16) (hd : 0 ≤ δ)
    (h : 1 < (1+δ)*(1-z^2/n)) : z^2 < 16*δ := by
  field_simp at h
  nlinarith [mul_nonneg hd (sq_nonneg z)]

theorem centering (d : ι → ℝ) (m u : ℝ)
    (h : ∑ i, (d i-m) = 0) :
    ∑ i, (u-d i)^2 =
      (Fintype.card ι : ℝ)*(u-m)^2 + ∑ i, (d i-m)^2 := by
  have eq (i : ι) : (u-d i)^2 =
      (u-m)^2+(d i-m)^2-2*(u-m)*(d i-m) := by ring
  simp_rw [eq]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, h, sum_const, card_univ,
    nsmul_eq_mul]
  ring

theorem peak (σ v : ℝ) :
    1-9/5*(v^2+σ) = (1-9/5*σ)-9/5*v^2 := by ring

theorem threshold (σ : ℝ) : 0 < 1-9/5*σ ↔ σ < 5/9 := by constructor <;> intro h <;> linarith

theorem area (b r : ℝ) (h : 9/5*r^2 = b) :
    2*(b*r-3/5*r^3) = 4/3*b*r := by
  linear_combination -2*r/3*h

theorem energy (b r : ℝ) (h : 9/5*r^2 = b) :
    21/1210/2*(4/3*b*r)^2 = 28/3267*b^3 := by
  linear_combination 28/3267*b^2*h

theorem volumeMoment (d : ℝ) (hd : 0 < d) :
    1 - 3*d/(d+2) + 3*d/(d+4) - d/(d+6) =
    48/((d+2)*(d+4)*(d+6)) := by
  field_simp
  ring

theorem examples :
    (48:ℝ)/(5*7*9) = 16/105 ∧ (16:ℝ)/2^15 = 1/2048 ∧
    (4:ℝ)/2^4 = 1/4 ∧ (16:ℝ)/2^16 = 1/4096 := by norm_num

theorem exactlyRow (δ v : ℝ) (u s : ι → ℝ) (hu : vertex v u)
    (hs : vertex v s) (hd : 0 < δ) (he : 2*δ ≤ (1+δ)*v^2) :
    hit δ u s ↔ s = u := by
  have a : hit δ u u := attained δ (fun _ : Unit => u) (fun _ => hu.1) hd ()
  exact ⟨fun h => uniqueWord δ v u s u hu.1 hs hu hd.le he h a,
    fun h => by rw [h]; exact a⟩

theorem kernelLoss (t δ n φ : ℝ)
    (h : t^2 ≤ n*δ) (hk : φ ≤ 1-9/5*t^2+25/24*t^4) :
    φ ≤ 1-(9/5-25/24*n*δ)*t^2 := by
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg t)]

theorem lowerBall (δ R n : ℝ) (hn : 0 < n) (hd : 0 < δ)
    (h : R < n*δ/((1+δ)*(9/5))) :
    1 < (1+δ)*(1-(9/5)*R/n) := by
  field_simp at h ⊢
  linarith

theorem upperBall (δ R n c : ℝ) (hn : 0 < n) (hd : 0 < δ) (hc : 0 < c)
    (h : 1 < (1+δ)*(1-c*R/n)) : R < n*δ/((1+δ)*c) := by
  field_simp at h ⊢
  linarith

theorem tubeSpread (x y R : ℝ) (h : x^2+y^2 ≤ R^2) :
    (x-y)^2 ≤ 2*R^2 := by nlinarith [sq_nonneg (x+y)]

theorem halfTurn (w t : ℝ) (hw : 0 ≤ w) (hu : w ≤ 9/4) (ht : |t| ≤ 1/2) :
    0 < 1-(w*t)^2/2 := by
  have h : |w*t| ≤ 9/8 := by
    rw [abs_mul, abs_of_nonneg hw]
    nlinarith [mul_le_mul_of_nonneg_left ht hw]
  rw [abs_le] at h
  nlinarith

end
end RayJunction
