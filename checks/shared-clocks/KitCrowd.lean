import KitEcho
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-! Local terms and bounds for KIT_CROWD.md. Probabilistic identities used
as inputs in the scalar lemmas are derived in the accompanying note. -/
namespace KitCrowd
open Filter Topology

def code (s : Bool) : ℕ := if s then 81 else 145
def sign (s : Bool) : ℤ := if s then 1 else -1
def wall (a b : Bool) : ℤ := if a = b then 0 else 1
def iso (a b c : Bool) := wall a b * wall b c
def lone (a b c : Bool) := sign b * iso a b c
def W (a b c : Bool) := KitEcho.work (code a) (code b) (code c)

-- The two contestants offer work to a vacancy at c. Rates use units 1/12.
def rate (a b c d e : Bool) : ℤ :=
  let p := 6 + (W a b c - W c d e) / 6
  p * wall b c + (12-p) * wall c d

theorem earned : ∀ a b c : Bool,
    W a b c = 20 - 6*(wall a b + wall b c) := by decide +kernel

theorem ticket : ∀ a b c d e : Bool,
    6 * rate a b c d e =
    (36 + W a b c - W c d e) * wall b c +
    (36 + W c d e - W a b c) * wall c d := by decide +kernel

def da (a b c d e : Bool) : ℤ :=
  iso a b (!c) + iso b (!c) d + iso (!c) d e -
  (iso a b c + iso b c d + iso c d e)

def dw (b c d : Bool) : ℤ := 2 - 2*(wall b c + wall c d)

theorem singletons : ∀ a b c d e : Bool,
    da a b c d e = 1 + wall a b - wall b c - wall c d + wall d e -
    2*(iso a b c + iso c d e) := by decide

theorem wall_drift : ∀ a b c d e : Bool,
    rate a b c d e * dw b c d = -24 * iso b c d := by decide +kernel

theorem rate_error : ∀ a b c d e : Bool,
    6 * |rate a b c d e - 5*(wall b c + wall c d)| ≤
    rate a b c d e * da a b c d e + 24*iso b c d +
    12*(iso a b c + iso c d e) := by decide +kernel

-- A changed sign toggles at most three signed singleton terms.
def delta (a b c d e : Bool) : ℤ :=
  -18*sign c + 3*(lone a b (!c) + lone b (!c) d + lone (!c) d e -
    (lone a b c + lone b c d + lone c d e))

theorem bounded_jump : ∀ a b c d e : Bool, |delta a b c d e| ≤ 27 := by decide

-- The local discrepancy is a difference of translates. Complete the word
-- by true four times to get one convenient primitive for that difference.
def defect (a b c d e : Bool) := rate a b c d e * delta a b c d e + 132*lone b c d
def flux (a b c d : Bool) : ℤ :=
  defect a b c d true + defect b c d true true +
  defect c d true true true + defect d true true true true

set_option maxHeartbeats 800000 in
theorem local_flux : ∀ a b c d e : Bool,
    defect a b c d e = flux a b c d - flux b c d e := by decide +kernel

theorem signed_drift {I : Type} [Fintype I] (p : Equiv.Perm I) (s : I → Bool) :
    (∑ i, rate (s i) (s (p i)) (s (p (p i))) (s (p (p (p i)))) (s (p (p (p (p i))))) *
          delta (s i) (s (p i)) (s (p (p i))) (s (p (p (p i)))) (s (p (p (p (p i)))))) =
    -132 * ∑ i, lone (s (p i)) (s (p (p i))) (s (p (p (p i)))) := by
  let g := fun i => flux (s i) (s (p i)) (s (p (p i))) (s (p (p (p i))))
  apply eq_of_sub_eq_zero
  rw [neg_mul, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ i, (g i - g (p i)) := Finset.sum_congr rfl fun _ _ => local_flux _ _ _ _ _
    _ = 0 := by rw [Finset.sum_sub_distrib, Equiv.sum_comp p g, sub_self]

/-- The first singleton changes 9 S + 3 L by 21. Correcting the two
uniform endpoints by 11 leaves 10 units for a possible reversal. -/
theorem excursion (n q b err : ℝ) (he : |err| ≤ 49*b)
    (h : (1-q)*(9*n-11) - q*(9*n-11) - (9*n-21) = err) :
    |2*(9*n-11)*q-10| ≤ 49*b := by
  rw [show 2*(9*n-11)*q-10 = -err by linarith, abs_neg]
  exact he

theorem wall_mean (r m n w a : ℝ) (hm : 0 ≤ m) (hw : 0 ≤ w) (ha : a ≤ w)
    (hb : a = m*(n-2*w))
    (he : r ≤ -m*(n-4*a)/6 + 2*a/3) : r ≤ m*n/2 := by
  nlinarith [mul_le_mul_of_nonneg_left ha hm, mul_nonneg hm hw]

theorem sorting (u v w a m n : ℝ) (hm : 0 ≤ m) (hn : 1 ≤ n)
    (ha : a ≤ w) (hw : 0 ≤ w)
    (hd : u ≤ -(5/3)*w + 2*(n-1)*((v-m*(n-4*a))/6+2*a/3)+2*m*n*(n-1)) :
    u - (n-1)/3*v + (2/3)*(n-1)*(-2*a+2*m*(n-2*w)) ≤
      -(5/3)*w + 3*m*n*(n-1) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hn) hm
  have h₂ := mul_nonneg h₁ (show 0 ≤ 2*w-a by linarith)
  linarith

theorem upper (p w m n : ℝ) (hw : 2*p ≤ w)
    (hd : 0 ≤ -(5/3)*w + 3*m*n*(n-1)) : p ≤ 9/10*m*n*(n-1) := by linarith

theorem lower (p m n g : ℝ) (hn : 0 < n)
    (hg : g = n*(n^2-1)/6)
    (hd : 0 ≥ -(5/6)*n^2*p + m*n*g - 4*m*n*g*p) :
    m*(n^2-1) ≤ (5 + 4*m*(n^2-1))*p := by
  rw [hg] at hd
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  linarith


-- Counting in either direction. Keep the sign of a completed pair if
-- the update is to be inverted given the signed crossing.
def hit (x : ℤ) : ℤ := if x = 2 then 1 else if x = -2 then -1 else 0
def remnant (x : ℤ) := x - 2*hit x

theorem register (r z : ℤ) (hr : -1 ≤ r ∧ r ≤ 1) (hz : z = -1 ∨ z = 1) :
    (-1 ≤ remnant (r+z) ∧ remnant (r+z) ≤ 1) ∧
    (hit (r+z) ≠ 0 → remnant (r+z) = 0) ∧
    remnant (r+z) + 2*hit (r+z) - z = r := by
  unfold remnant hit
  split_ifs <;> omega

theorem completed_pair (n displacement : ℝ)
    (h : |displacement - n*(-2)| ≤ n) : displacement ≤ -n := by
  linarith [(abs_le.mp h).2]

-- Over one epoch, a is all ticks and b those against its sign.
theorem epoch (n a b x : ℝ) (h : |x-2*n*(a-2*b)| ≤ 3*n) :
    |2*n*a-x-4*n*b| ≤ 3*n := by
  rw [show 2*n*a-x-4*n*b = -(x-2*n*(a-2*b)) by ring, abs_neg]
  exact h

-- E is the integrated mismatch, v the variation of the approximate
-- martingale, l its uniform error, h the number of sign epochs.
theorem wrong_way (n l e v w : ℝ) (hl : 4*l ≤ n) (hw : 0 ≤ w)
    (h : n*w ≤ e+v+2*l*w) : n*w ≤ 2*(e+v) := by
  nlinarith [mul_le_mul_of_nonneg_right hl hw]

theorem clock_error (n l e v h w b a x t : ℝ) (hn : 0 ≤ n)
    (hl : 4*l ≤ n) (hh : 0 ≤ h) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hwit : b ≤ h+w) (hopp : n*w ≤ e+v+2*l*w)
    (hx : |x-t| ≤ e+v+2*l*h) (ha : |2*n*a-x-4*n*b| ≤ 3*n*h) :
    |2*n*a-t| ≤ 9*(e+v)+8*n*h := by
  have h₁ := wrong_way n l e v w hl hw hopp
  have h₂ := mul_le_mul_of_nonneg_left hwit hn
  have h₃ := mul_le_mul_of_nonneg_right hl hh
  have h₄ := mul_nonneg hn hb
  have h₅ := mul_nonneg hn hh
  have h₆ : 0 ≤ e+v := by linarith [mul_nonneg hn hw]
  rw [abs_le] at hx ha ⊢
  constructor <;> linarith

theorem no_drive (n l a v : ℝ) (hl : 4*l ≤ n) (ha : 0 ≤ a)
    (h : n*a ≤ v+2*l*a) : 2*n*a ≤ 4*v := by
  nlinarith [mul_le_mul_of_nonneg_right hl ha]

/-- Conditional limit of the reversal rate per unit rescaled uniform time.
The stochastic proof supplies the small excess-birth count and excursion law. -/
theorem turn_limit (n q b : ℕ → ℝ) (hn : Tendsto n atTop atTop)
    (hb : Tendsto b atTop (𝓝 0))
    (he : ∀ᶠ i in atTop, |2*(9*n i-11)*q i-10| ≤ 49*b i) :
    Tendsto (fun i => n i * q i) atTop (𝓝 (5/9)) := by
  have hz : Tendsto (fun i => 49*b i) atTop (𝓝 0) := by
    simpa using hb.const_mul 49
  have hs : Tendsto (fun i => 2*(9*n i-11)*q i) atTop (𝓝 10) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun i => 10-49*b i) atTop (𝓝 10) by simpa using hz.const_sub 10)
      (show Tendsto (fun i => 10+49*b i) atTop (𝓝 10) by simpa using hz.const_add 10) ?_ ?_
    · filter_upwards [he] with i h using by linarith [(abs_le.mp h).1]
    · filter_upwards [he] with i h using by linarith [(abs_le.mp h).2]
  have hi : Tendsto (fun i => (n i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hn
  have hd : Tendsto (fun i => 18-22*(n i)⁻¹) atTop (𝓝 18) := by
    simpa using (hi.const_mul 22).const_sub 18
  have hr := hs.div hd (by norm_num : (18:ℝ) ≠ 0)
  rw [show (5:ℝ)/9 = 10/18 by norm_num]
  apply hr.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 2)] with i hi'
  have pos : 0 < n i := by linarith
  change 2*(9*n i-11)*q i / (18-22*(n i)⁻¹) = n i * q i
  have nz : 18-22*(n i)⁻¹ ≠ 0 := by
    rw [← div_eq_mul_inv, sub_ne_zero]
    exact ne_of_gt ((div_lt_iff₀ pos).mpr (by linarith))
  rw [div_eq_iff nz]
  field_simp
  ring


-- The stopped inter-tick walk, with endpoints -a and b.
noncomputable def delay (a b x : ℝ) := (x+a)*(b-x)/2

theorem exit_equation (a b x : ℝ) :
    delay a b (-a) = 0 ∧ delay a b b = 0 ∧
    delay a b (x+1) + delay a b (x-1) - 2*delay a b x = -1 := by
  unfold delay
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem passive_delay (n : ℝ) :
    delay (n+1) (2*n) 0 = n*(n+1) ∧ delay (2*n) (n+1) 0 = n*(n+1) := by
  unfold delay
  constructor <;> ring

/-- Optional sampling bounds and the direction count are inputs. This
controls the mean of the worst error, also for a growing number of sites. -/
theorem clock_limit (e v h err : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (hh : Tendsto h atTop (𝓝 0))
    (hc : ∀ᶠ i in atTop, 0 ≤ err i ∧ err i ≤ 9*(e i+v i)+8*h i) :
    Tendsto err atTop (𝓝 0) := by
  have hu : Tendsto (fun i => 9*(e i+v i)+8*h i) atTop (𝓝 0) := by
    simpa using ((he.add hv).const_mul 9).add (hh.const_mul 8)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (hc.mono fun _ h => h.1) (hc.mono fun _ h => h.2)

end KitCrowd
