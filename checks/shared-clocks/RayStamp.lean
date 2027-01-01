import Mathlib

/- The two contacts use equal effective inertias. The reflection with
   coordinates (drive, donor normal, blank bank) uses normal (1,a,b).
   The free flights, ideal routing hardware and probability model are in
   CLOCK_RAY_STAMP.md. -/
namespace RayStamp
noncomputable section

def impulse (a b s d w : ℝ) := 2 * (s + a*d + b*w) / 3

def hit (a b s d w : ℝ) : ℝ × ℝ × ℝ :=
  let k := impulse a b s d w
  (s-k, d-a*k, w-b*k)

theorem energy (a b s d w : ℝ) (ha : a^2 = 1) (hb : b^2 = 1) :
    let p := hit a b s d w
    p.1^2 + p.2.1^2 + p.2.2^2 = s^2+d^2+w^2 := by
  dsimp [hit]
  have hi : 3*impulse a b s d w = 2*(s+a*d+b*w) := by unfold impulse; ring
  linear_combination (impulse a b s d w)^2 * ha + (impulse a b s d w)^2 * hb +
    impulse a b s d w * hi

theorem undo (a b s d w : ℝ) (ha : a^2 = 1) (hb : b^2 = 1) :
    let p := hit a b s d w
    hit a b p.1 p.2.1 p.2.2 = (s,d,w) := by
  have hi : impulse a b (s-impulse a b s d w) (d-a*impulse a b s d w)
      (w-b*impulse a b s d w) = -impulse a b s d w := by
    unfold impulse
    linear_combination (-4*(s+a*d+b*w)/9)*ha + (-4*(s+a*d+b*w)/9)*hb
  dsimp [hit]
  rw [hi]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem twoHits (u : ℝ) :
    let p := hit (-1) (-1) u 0 0
    p = (u/3,2*u/3,2*u/3) ∧
      hit 1 (-1) p.1 p.2.1 0 = (-u/3,0,2*u/3) := by
  simp only [hit, impulse, Prod.mk.injEq]
  constructor <;> exact ⟨by ring, by ring, by ring⟩

theorem wrongSign (u : ℝ) :
    let p := hit (-1) (-1) u 0 0
    (hit (-1) 1 p.1 p.2.1 0).2.1 = 4*u/9 := by
  dsimp [hit,impulse]
  ring

theorem drift (u t gap : ℝ) (h : (u/3+2*u/3)*t=gap) :
    (2*u/3)*t = 2*gap/3 := by linarith

variable {ι : Type} [Fintype ι]
def shaft (g v : ι → ℝ) := ∑ i, g i * v i
def addNormal (g v : ι → ℝ) (d : ℝ) (i : ι) := v i + g i * (d / Fintype.card ι)

theorem normal (g v : ι → ℝ) (hg : ∀ i, g i ^ 2 = 1)
    (hn : 0 < Fintype.card ι) (d : ℝ) :
    shaft g (addNormal g v d) = shaft g v + d := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  unfold shaft addNormal
  simp_rw [mul_add, ← mul_assoc, ← sq, hg, one_mul]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ hd]

theorem recover (g v : ι → ℝ) (d : ℝ) :
    addNormal g (addNormal g v d) (-d) = v := by
  funext i
  unfold addNormal
  ring

theorem bankEnergy (g : ι → ℝ) (hg : ∀ i, g i ^ 2 = 1)
    (hn : 0 < Fintype.card ι) (u : ℝ) :
    (∑ i, (addNormal g 0 (2*u/3) i)^2) / 2 =
      4/9 * (u^2/(2*Fintype.card ι)) := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp only [addNormal, Pi.zero_apply, zero_add, mul_pow, hg, one_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

def readSign (p x : ℝ) : ℝ := if 0 < p*x then 1 else -1

theorem decode (z p e : ℝ) (hz : z^2 = 1) (he : |e| < |p|) :
    readSign p (z*p + e) = z := by
  unfold readSign
  rcases sq_eq_one_iff.mp hz with rfl | rfl <;>
    rcases le_total 0 p with h | h
  all_goals
    first | rw [abs_of_nonneg h] at he | rw [abs_of_nonpos h] at he
    obtain ⟨hl,hr⟩ := abs_lt.mp he
    split <;> first | rfl | nlinarith

omit [Fintype ι] in
theorem copy (g e : ι → ℝ) (hg : ∀ i, g i ^ 2 = 1) (p : ℝ) (he : ∀ i, |e i| < |p|) :
    (fun i => readSign p (g i*p + e i)) = g := by
  funext i
  exact decode _ _ _ (hg i) (he i)

theorem transmit (g v e f : ι → ℝ) (hg : ∀ i, g i ^ 2 = 1)
    (hv : shaft g v = 0) (hn : 0 < Fintype.card ι) (u : ℝ)
    (he : ∀ i, |e i| < |(2*u/3) / Fintype.card ι|)
    (hf : ∀ i, |f i| < |(2*u/3) / Fintype.card ι|) :
    let p := hit (-1) (-1) u (shaft g v) 0
    let r := addNormal g v (p.2.1 - shaft g v)
    let q := hit 1 (-1) p.1 (shaft g r) 0
    let scale := (2*u/3) / Fintype.card ι
    addNormal g r (q.2.1 - shaft g r) = v ∧
    (fun i => readSign scale (addNormal g 0 p.2.2 i + e i)) = g ∧
    (fun i => readSign scale (addNormal g 0 q.2.2 i + f i)) = g := by
  have first := (twoHits u).1
  have second := (twoHits u).2
  rw [first] at second
  simp only [hv, first, sub_zero, normal g _ hg hn, zero_add, second, zero_sub, recover,
    true_and]
  exact ⟨by simpa only [addNormal, Pi.zero_apply, zero_add] using copy g e hg _ he,
    by simpa only [addNormal, Pi.zero_apply, zero_add] using copy g f hg _ hf⟩

theorem sharp (p : ℝ) :
    (1:ℝ)*p + (-p) = (-1)*p + p := by ring

theorem resolution (n u e : ℝ) (hn : 0 < n) (he : 0 ≤ e) :
    e < |2*u/(3*n)| ↔ (9/8)*n*e^2 < u^2/(2*n) := by
  rw [abs_div, abs_of_pos (show 0 < 3*n by positivity), lt_div_iff₀ (by positivity),
      lt_div_iff₀ (by positivity)]
  have h : e*(3*n) < |2*u| ↔ (e*(3*n))^2 < |2*u|^2 :=
    (sq_lt_sq₀ (by positivity) (abs_nonneg _)).symm
  rw [h, sq_abs]
  constructor <;> intro h' <;> nlinarith

theorem fidelity {a b : ℝ} (ha : 1 - (2*(44/7)/2048/3)^2/6 ≤ a)
    (hb : 1 - ((44/7)/512)^2/12 ≤ b) :
    1 - 1/65536 ≤ a*b := by
  have hp : 0 ≤ a := by linarith
  have hq : 0 ≤ 1 - ((44/7:ℝ)/512)^2/12 := by norm_num
  exact le_trans (by norm_num) (mul_le_mul ha hb hq hp)

theorem margins {l : ℝ} (hl : 1/4 ≤ l ∧ l ≤ 27/100) :
    1/2000 < l*(9/64)*(9/50)-1/200-1/2048-1/4000 ∧
    1/2000 < (1-l)*(7/8)*(17/256)-l*(17/128)-1/200-1/2048-1/4000 := by
  constructor <;> linarith

end
end RayStamp
