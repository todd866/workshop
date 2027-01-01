import Mathlib

/- Local pairing without reading a type label. All outputs below are masses
   before division by the common patch expansion factor. -/
namespace RayBrood
noncomputable section

def retention (a : ℝ) := (1+2*a)/3
def pool (l i : ℝ) := 1-l*i
def scale (l i : ℝ) := 1+pool l i/2
def independent (k w : ℝ) := w*(1-k)+(1-w)*k
def migrants (l k w i m : ℝ) := (1-l)*i + independent k w*m
def pure (l k w i m : ℝ) :=
  i + k*w*m + migrants l k w i m ^ 2 / (2*pool l i)
def mixed (l k w i m : ℝ) :=
  (1-k)*m + migrants l k w i m * (pool l i-migrants l k w i m) / pool l i
def share (i m : ℝ) := i+m/2

theorem pairBias (a : ℝ) :
    3/8 ≤ retention a ↔ 1/16 ≤ a := by
  unfold retention
  constructor <;> intro h <;> linarith

theorem count (l k w i m : ℝ) (hp : pool l i ≠ 0) :
    share (pure l k w i m) (mixed l k w i m) =
      ((3-l)*i + (1+w)*m)/2 := by
  unfold share pure mixed
  field_simp
  unfold migrants independent pool
  ring

theorem change (l k w i m : ℝ) (hp : pool l i ≠ 0) :
    share (pure l k w i m) (mixed l k w i m) - scale l i*share i m =
      ((w-1/2)*m-l*i*(1-share i m))/2 := by
  rw [count l k w i m hp]
  unfold scale pool share
  ring

def level (i : ℝ) := 2*i*(1-i)/(1+i)
def poly (k i : ℝ) := (8*k-(3-i)*(1-i))*(3-i)+4*i*k^2*(1-i)

theorem levelTest (k i m : ℝ) (hi : 0 ≤ i) (hu : i ≤ 1) :
    share (pure (1/3) k (2/3) i m) (mixed (1/3) k (2/3) i m) =
      scale (1/3) i*share i m ↔ m = level i := by
  have hp : pool (1/3) i ≠ 0 := by unfold pool; linarith
  rw [count _ _ _ _ _ hp]
  unfold level scale pool share
  rw [eq_div_iff (by linarith : 1+i ≠ 0)]
  constructor <;> intro h <;> linarith

theorem levelDrift (k i : ℝ) (hi : 0 ≤ i) (hu : i ≤ 1) :
    pure (1/3) k (2/3) i (level i) - i*scale (1/3) i =
    i*(1-i)*poly k i/(6*(1+i)^2*(3-i)) := by
  have h1 : 0 < 1+i := by linarith
  have h2 : 0 < 3-i := by linarith
  have h3 : 0 < 1-1/3*i := by linarith
  unfold pure scale migrants independent level pool poly
  field_simp
  ring

theorem high (k i : ℝ) (hk : 3/8 ≤ k) (hi : 0 < i) (hu : i ≤ 1) :
    0 < poly k i := by
  have a : 0 < 8*k-(3-i)*(1-i) := by nlinarith
  have b : 0 < 3-i := by linarith
  have d : 0 ≤ 1-i := by linarith
  exact add_pos_of_pos_of_nonneg (mul_pos a b) (by positivity)

theorem lowIncreasing (k u v : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 3/8)
    (hu : 0 ≤ u) (hv : v ≤ 1) (h : u < v) : poly k u < poly k v := by
  have k2 : k^2 ≤ 9/64 := by nlinarith
  have c : 4*k^2*(1-u-v) ≥ -9/16 := by
    nlinarith [mul_nonneg (sq_nonneg k) (show 0 ≤ 2-u-v by linarith)]
  have z : 0 < (3-v)^2+(1-u)*(6-u-v)-8*k+4*k^2*(1-u-v) := by
    nlinarith [mul_nonneg (show 0 ≤ 1-u by linarith) (show 0 ≤ 6-u-v by linarith)]
  unfold poly
  linarith [mul_pos (sub_pos.mpr h) z]

theorem lowRoot (k : ℝ) (hk : 0 < k) (hk' : k < 3/8) :
    ∃! i : ℝ, i ∈ Set.Ioo (0:ℝ) 1 ∧ poly k i = 0 := by
  have a : poly k 0 < 0 := by unfold poly; linarith
  have b : 0 < poly k 1 := by unfold poly; linarith
  have hc : Continuous (poly k) := by unfold poly; fun_prop
  obtain ⟨i,hi,hz⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (poly k 0) (poly k 1) from ⟨a.le,b.le⟩)
  refine ⟨i, ⟨⟨?_,?_⟩,hz⟩, ?_⟩
  · exact lt_of_le_of_ne hi.1 (by intro e; subst i; linarith)
  · exact lt_of_le_of_ne hi.2 (by intro e; subst i; linarith)
  · rintro v ⟨hv,h0⟩
    rcases lt_trichotomy v i with h|h|h
    · linarith [lowIncreasing _ _ _ hk.le hk'.le hv.1.le hi.2 h]
    · exact h
    · linarith [lowIncreasing _ _ _ hk.le hk'.le hi.1 hv.2.le h]

theorem randomBracket :
    poly (1/3) (8214921/100000000) < 0 ∧
    0 < poly (1/3) (8214922/100000000) := by
  norm_num [poly]

/-- Weighted mass of the paired resident when facing the early receiver.
    'pure' and 'mixed' are still unnormalised. -/
def weight (i m : ℝ) := 1 - i - 23/40*m

theorem fastIdentity (k i m : ℝ) (hp : pool (3/32) i ≠ 0) :
    scale (3/32) i - pure (3/32) k (5/6) i m - 23/40 * mixed (3/32) k (5/6) i m -
      scale (3/32) i * weight i m =
    -m/6 + 3/64*i*(1-i-m/2) + 3/40*(scale (3/32) i*m - mixed (3/32) k (5/6) i m) := by
  have e := count (3/32) k (5/6) i m hp
  unfold weight
  unfold share at e
  unfold scale pool at *
  linarith

theorem mixedLower (k i m : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hi : 0 ≤ i) (hm : 0 ≤ m) (ht : i+m ≤ 1) :
    29/32*i*(1-i-m) ≤ mixed (3/32) k (5/6) i m := by
  have h : 0 ≤ 1-i-m := by linarith
  have h1 : 0 < pool (3/32) i := by unfold pool; linarith
  have h2 : pool (3/32) i ≤ 1 := by unfold pool; linarith
  have ha : 29/32*i ≤ migrants (3/32) k (5/6) i m := by
    unfold migrants independent
    nlinarith [mul_nonneg (show 0 ≤ 1-k by linarith) hm]
  have hb : 1-i-m ≤ pool (3/32) i - migrants (3/32) k (5/6) i m := by
    unfold pool migrants independent
    nlinarith
  unfold mixed
  apply le_add_of_nonneg_of_le (mul_nonneg (by linarith) hm)
  apply (le_div_iff₀ h1).mpr
  exact (mul_le_of_le_one_right (by positivity) h2).trans
    (mul_le_mul ha hb h (le_trans (by positivity) ha))

theorem fastDrop (k i m : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hi : 0 ≤ i) (hm : 0 ≤ m) (ht : i+m ≤ 1) :
    scale (3/32) i - pure (3/32) k (5/6) i m - 23/40 * mixed (3/32) k (5/6) i m -
      scale (3/32) i * weight i m ≤ -(m+i*(1-i-m))/50 := by
  rw [fastIdentity k i m (by unfold pool; linarith)]
  have lo := mixedLower k i m hk hk' hi hm ht
  unfold scale pool
  linarith [mul_nonneg hi (show 0 ≤ 1-i-m by linarith),
    mul_nonneg (show 0 ≤ 1-i by linarith) hm]

theorem slowDrop (k i m : ℝ) (hm : 0 ≤ m) (ht : i+m ≤ 1) :
    share (pure (3/32) k (1/2) i m) (mixed (3/32) k (1/2) i m) -
      scale (3/32) i * share i m = -(3/64)*i*(1-share i m) := by
  rw [change _ _ _ _ _ (by unfold pool; linarith)]
  ring

/-- In the two-type blind contest, moving towards the independent strategy
    increases its pure patch frequency. The other pure frequency decreases.
    These inequalities bound one derivative used in the comparison proof. -/
theorem pairedBound (k h m D r : ℝ) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hd : 0 < D) (hu : D ≤ 1) (er : r ≤ 1) (hz : D*r = h+(1+k)/3*m) :
    (h+k/3*m+(D*r)^2/(2*D))/(1+D/2) ≤ r := by
  have hf : (D*r)^2/(2*D) = D*r^2/2 := by field_simp
  rw [hf,div_le_iff₀ (by positivity : 0 < 1+D/2)]
  linarith [mul_le_of_le_one_left hr hu,
    mul_le_mul_of_nonneg_left (show r^2 ≤ r by nlinarith) hd.le]

theorem slopeBound (k r v : ℝ) (hk : 0 < k) (hr : 0 ≤ r)
    (hu : r ≤ 1) (hv : v ≤ r) :
    -k/3-(1+k)*r/3+(r^2+v)/6 < 0 := by
  nlinarith

theorem pairedReceiverGain (m : ℝ) (hm : 0 < m) :
    0 < ((83/48:ℝ)-3/2)*m := by
  exact mul_pos (by norm_num) hm

/-- Linearized rare-type block. t is mean offspring against H, b is
    the probability of winning two sites. l is the pure vacancy probability. -/
def margin (k l t b : ℝ) := 3/4-t/2+k*l*b

def first (k b i m : ℝ) := i+k*b*m
def second (k l t b i m : ℝ) := (1-l)*i+(t-2*k*b)*m

theorem witness (k l t b : ℝ) :
    first k b (2*k*b) 1 = 3/2*(2*k*b) ∧
    second k l t b (2*k*b) 1 = 3/2-2*margin k l t b := by
  unfold first second margin
  constructor <;> ring

theorem twoSteps (k l t b : ℝ) :
    first k b (first k b (2*k*b) 1) (second k l t b (2*k*b) 1) =
      (3/2)^2*(2*k*b)-2*k*b*margin k l t b ∧
    second k l t b (first k b (2*k*b) 1) (second k l t b (2*k*b) 1) =
      (3/2)^2-(3+2*(t-2*k*b))*margin k l t b := by
  unfold first second margin
  constructor <;> ring

theorem simultaneous (a : ℝ) (hu : a ≤ 1) :
    let k := retention a
    ((0 < margin k (1/3) (5/3) (2/3) ∧
      0 < margin k (3/32) (3/2) (1/2) ∧
      0 < margin k 0 (61/48) (5/16)) ↔ 1/16 < a) ∧
    margin k (3/32) (11/6) (5/6) < 0 := by
  dsimp [retention, margin]
  refine ⟨⟨fun h => ?_,fun h => ?_⟩,?_⟩
  · linarith [h.1]
  · refine ⟨?_,?_,?_⟩ <;> linarith
  · linarith

end
end RayBrood
