import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.GCD

/-! A certificate for averaging the matrix trace on a rational comparison
cycle. See docs/FIRST_RETURN_TRACE.md for the model and sharpness argument. -/
namespace FirstReturnTrace

open Finset

/-- The box of differences of two s-digit pairs meets only the zero relation. -/
def Clear (s q : ℕ) (a b : ℤ) : Prop :=
  ∀ j k : ℤ, |j| < (s : ℤ) → |k| < (s : ℤ) →
    (q : ℤ) ∣ a*j+b*k → j = 0 ∧ k = 0

theorem digitGap {s : ℕ} (i u : Fin s) : |(i.val : ℤ)-u.val| < (s : ℤ) := by
  rw [abs_lt]
  omega

theorem shortMultiple {s : ℕ} {n : ℤ} (d : (s : ℤ) ∣ n)
    (bound : |n| < (s : ℤ)) : n = 0 := by
  obtain ⟨z, rfl⟩ := d
  rw [abs_lt] at bound
  rcases lt_trichotomy z 0 with hz|hz|hz
  · have h : z ≤ -1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left h (Int.natCast_nonneg s)]
  · rw [hz, mul_zero]
  · have h : 1 ≤ z := by omega
    nlinarith [mul_le_mul_of_nonneg_left h (Int.natCast_nonneg s)]

def residual {s : ℕ} (q : ℕ) (a b : ℤ) (i j v w k u : Fin s) : ℤ :=
  ((q : ℤ)*i.val-a*j.val) + (a*v.val-b*w.val) + (b*k.val-(q : ℤ)*u.val)

/-- Character sum over a complete cycle. -/
theorem filterSum {n : ℕ} {ζ : ℂ} (prim : IsPrimitiveRoot ζ n) (d : ℤ) :
    ∑ h ∈ range n, (ζ ^ d)^h = if (n : ℤ) ∣ d then (n : ℂ) else 0 := by
  by_cases hd : (n : ℤ) ∣ d
  · simp [hd, (prim.zpow_eq_one_iff_dvd d).mpr hd]
  rw [ite_eq_right hd]
  have hne : ζ ^ d ≠ 1 := mt (prim.zpow_eq_one_iff_dvd d).mp hd
  have hp : (ζ ^ d)^n = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, prim.zpow_eq_one, one_zpow]
  exact (mul_eq_zero.mp (show (∑ h ∈ range n, (ζ ^ d)^h)*(ζ^d-1) = 0 by
    rw [geom_sum_mul, hp, sub_self])).resolve_right (sub_ne_zero.mpr hne)

/-- The inverse rotation gives an actual return residue pair when
    the two sides together generate the residue group. -/
theorem relationReturn (q a b j k t x y z : ℤ)
    (rel : a*j+b*k = q*t) (full : a*x+b*y+q*z = 1) :
    ∃ r : ℤ, q ∣ r*a-k ∧ q ∣ r*b+j := by
  refine ⟨k*x-j*y, ⟨-z*k-y*t, ?_⟩, ⟨z*j+x*t, ?_⟩⟩
  · linear_combination -y*rel + k*full
  · linear_combination x*rel - j*full

/-- At most q distinct pairs are available in the side alphabet. -/
theorem capacity {s q : ℕ} {a b : ℤ} (hq : 0 < q) (safe : Clear s q a b) :
    s^2 ≤ q := by
  have h : (0 : ℤ) < q := by omega
  let f (z : Fin s × Fin s) : ℤ := a*z.1.val+b*z.2.val
  let g (z : Fin s × Fin s) : Fin q :=
    ⟨(f z % q).toNat, by have := Int.emod_lt_of_pos (f z) h; omega⟩
  have inj : Function.Injective g := by
    intro x y he
    have e : (f x % q).toNat = (f y % q).toNat := congrArg Fin.val he
    have same : f x % q = f y % q := by
      have := Int.emod_nonneg (f x) h.ne'
      have := Int.emod_nonneg (f y) h.ne'
      omega
    have e₁ := Int.emod_add_mul_ediv (f x) q
    have e₂ := Int.emod_add_mul_ediv (f y) q
    have d : (q : ℤ) ∣ a*((x.1.val : ℤ)-y.1.val)+b*((x.2.val : ℤ)-y.2.val) := by
      refine ⟨f x / q - f y / q, ?_⟩
      rw [same] at e₁
      unfold f at *
      linarith
    have result := safe _ _ (digitGap x.1 y.1) (digitGap x.2 y.2) d
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  simpa [sq] using Fintype.card_le_of_injective g inj

/-- The three edge factors multiply to the character of the signed residual. -/
theorem factor {s : ℕ} (q : ℕ) (a b : ℤ) (i j v w k u : Fin s)
    (h : ℕ) (ζ : ℂ) (nz : ζ ≠ 0) :
    (ζ ^ ((q : ℤ)*i.val-a*j.val))^h * (ζ ^ (a*v.val-b*w.val))^h *
      (ζ ^ (b*k.val-(q : ℤ)*u.val))^h = (ζ ^ residual q a b i j v w k u)^h := by
  unfold residual
  rw [← mul_pow, ← mul_pow, zpow_add₀ nz, zpow_add₀ nz]

/-- Two side displacements per primary circuit. At q the errors to a and b are
at most E. Every earlier nonzero circuit misses every integer pair by
strictly more than G in the maximum norm. Negative indices use symmetry. -/
structure Passage (q : ℕ) (a b : ℤ) (x y E G : ℝ) : Prop where
  pos : 0 < q
  budget : 0 ≤ E
  stopX : |q*x-a| ≤ E
  stopY : |q*y-b| ≤ E
  miss : ∀ n : ℤ, n ≠ 0 → |n| < (q : ℤ) → ∀ u v : ℤ,
    G < max |n*x-u| |n*y-v|

theorem centered (q r : ℤ) (hq : 0 < q) :
    ∃ n : ℤ, 2*|n| ≤ q ∧ q ∣ r-n := by
  have hn := Int.emod_nonneg r hq.ne'
  have hu := Int.emod_lt_of_pos r hq
  have hd := Int.emod_add_mul_ediv r q
  by_cases hh : 2*(r%q) ≤ q
  · exact ⟨r%q, by rw [abs_of_nonneg hn]; omega, r/q, by linarith⟩
  · exact ⟨r%q-q, by rw [abs_of_neg (sub_neg.mpr hu)]; omega, r/q+1, by linarith⟩

/-- An ideal short return in the nearer half of a cycle remains inside
the rejection radius of the actual orbit. No division in the estimate. -/
theorem transfer (q : ℕ) (hq : 0 < q) (a n i u : ℤ) (x E G : ℝ)
    (ne : 0 ≤ E) (stop : |q*x-a| ≤ E) (early : 2*|n| ≤ (q : ℤ))
    (small : 2*|(i : ℝ)| ≤ q*(2*G-E)) (rel : n*a-i = q*u) :
    |(n : ℝ)*x-u| ≤ G := by
  have id : (q : ℝ)*(n*x-u) = n*(q*x-a)+i := by
    have hh : (n : ℝ)*a-i = q*u := by exact_mod_cast rel
    linear_combination hh
  have half : 2*|(n : ℝ)| ≤ q := by exact_mod_cast early
  have qp : (0 : ℝ) < q := by exact_mod_cast hq
  apply le_of_mul_le_mul_left _ qp
  have b := abs_add_le ((n : ℝ)*(q*x-a)) (i : ℝ)
  rw [← id, abs_mul, abs_of_pos qp, abs_mul] at b
  nlinarith [mul_le_mul_of_nonneg_left stop (abs_nonneg (n : ℝ)),
    mul_le_mul_of_nonneg_right half ne]

variable {q s D : ℕ} {a b : ℤ} {x y E G : ℝ}

/-- Within the indicated box of residues the centered circuit index must vanish. -/
theorem noEarly (p : Passage q a b x y E G)
    {n i j : ℤ} (early : 2*|n| ≤ (q : ℤ))
    (hi : 2*|(i : ℝ)| ≤ q*(2*G-E)) (hj : 2*|(j : ℝ)| ≤ q*(2*G-E))
    (ri : (q : ℤ) ∣ n*a-i) (rj : (q : ℤ) ∣ n*b-j) : n = 0 := by
  obtain ⟨u, hu⟩ := ri
  obtain ⟨v, hv⟩ := rj
  by_contra hn
  have hp := p.pos
  exact (not_lt_of_ge (max_le
    (transfer q hp _ _ _ _ _ _ _ p.budget p.stopX early hi hu)
    (transfer q hp _ _ _ _ _ _ _ p.budget p.stopY early hj hv)))
    (p.miss n hn (by omega) u v)

/-- Primitivity follows from first passage, including both side numerators. -/
theorem primitive (p : Passage q a b x y E G) (margin : E ≤ 2*G) :
    ∃ i j k : ℤ, a*i+b*j+(q : ℤ)*k = 1 := by
  let h : ℤ := Int.gcd a b
  let g : ℤ := Int.gcd h q
  have gd : g ∣ h := Int.gcd_dvd_left h q
  have gq : g ∣ (q : ℤ) := Int.gcd_dvd_right h q
  have g0 : 0 ≤ g := Int.natCast_nonneg _
  have g1 : g = 1 := by
    by_contra gh
    have qp := p.pos
    obtain ⟨n, hn⟩ := gq
    have gp : g ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hn
      omega
    have ge : 2 ≤ g := by omega
    have np : 0 < n := by
      by_contra! h'
      have := mul_nonpos_of_nonneg_of_nonpos g0 h'
      omega
    have early : 2*|n| ≤ (q : ℤ) := by
      rw [abs_of_pos np, hn]
      exact mul_le_mul_of_nonneg_right ge np.le
    have small : 2*|((0 : ℤ) : ℝ)| ≤ q*(2*G-E) := by
      simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (sub_nonneg.mpr margin)
    obtain ⟨u, hu⟩ := dvd_trans gd (show h ∣ a from Int.gcd_dvd_left a b)
    obtain ⟨v, hv⟩ := dvd_trans gd (show h ∣ b from Int.gcd_dvd_right a b)
    exact np.ne' (noEarly p early small small
      ⟨u, by rw [hn, hu]; ring⟩ ⟨v, by rw [hn, hv]; ring⟩)
  have he : h = a*Int.gcdA a b+b*Int.gcdB a b := Int.gcd_eq_gcd_ab a b
  have ge : g = h*Int.gcdA h q+(q : ℤ)*Int.gcdB h q := Int.gcd_eq_gcd_ab h q
  refine ⟨Int.gcdA a b * Int.gcdA h q, Int.gcdB a b * Int.gcdA h q,
      Int.gcdB h q, ?_⟩
  linear_combination g1 - ge - Int.gcdA h q * he

/-- Certified alphabet without any assumption about the distribution
of the drift or a separate test for short signed relations. -/
theorem certified (p : Passage q a b x y E G)
    (margin : E ≤ 2*G) (sq : s ≤ q)
    (width : 2*((s : ℝ)-1) ≤ q*(2*G-E)) : Clear s q a b := by
  intro i j hi hj rel
  obtain ⟨l,m,k,bez⟩ := primitive p margin
  obtain ⟨t, ht⟩ := rel
  obtain ⟨r,⟨u,hu⟩,⟨v,hv⟩⟩ := relationReturn q a b i j t l m k ht bez
  obtain ⟨n,hn,⟨w, hw⟩⟩ := centered q r (by exact_mod_cast p.pos)
  have rj : (q : ℤ) ∣ n*a-j := ⟨u-w*a, by linear_combination hu - a*hw⟩
  have ri : (q : ℤ) ∣ n*b-(-i) := ⟨v-w*b, by linear_combination hv - b*hw⟩
  have size (z : ℤ) (hz : |z| < (s : ℤ)) : 2*|(z : ℝ)| ≤ q*(2*G-E) := by
    have hh : |(z : ℝ)|+1 ≤ s := by
      exact_mod_cast (show |z|+1 ≤ (s : ℤ) by omega)
    linarith
  have h := noEarly p hn (size j hj) (size (-i) (by rwa [abs_neg])) rj ri
  subst n
  simp at rj ri
  exact ⟨shortMultiple (s := q) ri (by omega), shortMultiple (s := q) rj (by omega)⟩

/-- Only the three trace equalities survive the divisibility test.
There may be more marks per primary wrap than symbols. -/
theorem signed {D : ℕ} (p : Passage q a b x y E G)
    (margin : E ≤ 2*G) (sq : s ≤ q) (sd : s ≤ D)
    (width : 2*((s : ℝ)-1) ≤ q*(2*G-E)) (i j v w k u : Fin s) :
    (↑(D*q) : ℤ) ∣ residual q a b i j v w k u ↔ i=u ∧ j=v ∧ w=k := by
  rw [Nat.cast_mul]
  have ok := certified p margin sq width
  have pq : (0 : ℤ) < q := by exact_mod_cast p.pos
  have res : residual q a b i j v w k u =
      (q : ℤ)*(i.val-u.val : ℤ)+a*(v.val-j.val : ℤ)+b*(k.val-w.val : ℤ) := by
    unfold residual
    ring
  rw [res]
  constructor
  · rintro ⟨l,hl⟩
    obtain ⟨e,f⟩ := ok _ _ (digitGap v j) (digitGap k w)
      ⟨D*l-(i.val-u.val : ℤ), by linear_combination hl⟩
    rw [e,f,mul_zero,mul_zero,add_zero,add_zero] at hl
    have div : (D : ℤ) ∣ (i.val-u.val : ℤ) :=
      ⟨l,mul_left_cancel₀ pq.ne' (by linear_combination hl)⟩
    have eq := shortMultiple div (lt_of_lt_of_le (digitGap i u) (by exact_mod_cast sd))
    omega
  · rintro ⟨rfl,rfl,rfl⟩
    simp

/-- Exact averaging on the rational comparison orbit. -/
theorem cancellation (p : Passage q a b x y E G)
    (margin : E ≤ 2*G) (sq : s ≤ q) (sd : s ≤ D) (dp : 0 < D)
    (width : 2*((s : ℝ)-1) ≤ q*(2*G-E)) {ζ : ℂ} (prim : IsPrimitiveRoot ζ (D*q))
    (i j v w k u : Fin s) :
    (∑ h ∈ range (D*q), (ζ ^ residual q a b i j v w k u)^h) / (↑(D*q) : ℂ)
      = if i=u ∧ j=v ∧ w=k then 1 else 0 := by
  have hn : (↑(D*q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.mul_pos dp p.pos))
  rw [filterSum prim]
  simp only [signed p margin sq sd width]
  split
  · exact div_self hn
  · exact zero_div _

/-- Averaging on the comparison orbit gives the trace for any three matrices. -/
theorem certifiedTrace (p : Passage q a b x y E G)
    (margin : E ≤ 2*G) (sq : s ≤ q) (sd : s ≤ D) (dp : 0 < D)
    (width : 2*((s : ℝ)-1) ≤ q*(2*G-E)) {ζ : ℂ} (prim : IsPrimitiveRoot ζ (D*q))
    (A B C : Fin s → Fin s → ℂ) :
    (∑ i, ∑ j, ∑ v, ∑ w, ∑ k, ∑ u, A i j * B v w * C k u *
        ((∑ h ∈ range (D*q), (ζ ^ residual q a b i j v w k u)^h) /
          (↑(D*q) : ℂ))) = ∑ i, ∑ j, ∑ k, A i j * B j k * C k i := by
  simp only [cancellation p margin sq sd dp width prim]
  simp [mul_ite, ite_and, sum_ite_irrel]

/-- Side errors at a mark grow only in proportion to the fraction of a
completed return. The primary count and time scale need not agree. -/
theorem scaledDrift (t q x a E : ℝ) (hq : 0 < q)
    (ht : 0 ≤ t) (endpt : t ≤ q) (stop : |q*x-a| ≤ E) :
    |t*x-t*(a/q)| ≤ E := by
  rw [show t*x-t*(a/q) = t*(q*x-a)/q by field_simp,
    abs_div, abs_of_pos hq, abs_mul, abs_of_nonneg ht, div_le_iff₀ hq]
  exact (mul_le_mul endpt stop (abs_nonneg _) hq.le).trans (mul_comm q E).le

/-- Noisy return expressed in observed displacements lifted within
the error margin of their ideal values. The observed final miss may have a
smaller upper bound ρ than the threshold τ used for earlier rejections. -/
theorem observedPassage {q : ℕ} (a b : ℤ) (x y ρ τ η : ℝ)
    (X Y : ℕ → ℝ) (hq : 0 < q) (nonneg : 0 ≤ ρ+η)
    (err : ∀ i, 0 < i → i ≤ q → |i*x-X i| ≤ η ∧ |i*y-Y i| ≤ η)
    (hit : |X q-a| ≤ ρ ∧ |Y q-b| ≤ ρ)
    (prior : ∀ i, 0 < i → i < q → ∀ u v : ℤ,
        τ < max |X i-u| |Y i-v|) : Passage q a b x y (ρ+η) (τ-η) := by
  have inside (t w u : ℝ) (e : |t-w| ≤ η) (h : |w-u| ≤ ρ) : |t-u| ≤ ρ+η := by
    exact (abs_sub_le t w u).trans (by linarith)
  have ex (i : ℕ) (hi : 0 < i) (hi' : i < q) (u v : ℤ) :
      τ-η < max |i*x-u| |i*y-v| := by
    have H := prior i hi hi' u v
    obtain ⟨e, f⟩ := err i hi hi'.le
    rw [abs_sub_comm] at e f
    rw [lt_max_iff] at H ⊢
    rcases H with h|h
    · left
      linarith [abs_sub_le (X i) (i*x) u]
    · right
      linarith [abs_sub_le (Y i) (i*y) v]
  obtain ⟨e,f⟩ := err q hq (by rfl)
  refine ⟨hq, nonneg, inside _ _ _ e hit.1, inside _ _ _ f hit.2, ?_⟩
  intro n hn hq' u v
  rcases lt_or_gt_of_ne hn with h|h
  · rw [abs_of_neg h] at hq'
    have H := ex n.natAbs (by omega) (by omega) (-u) (-v)
    have hn' : (n.natAbs : ℝ) = -(n : ℝ) := by
      rw [← Int.cast_natCast, show (n.natAbs : ℤ) = -n by omega, Int.cast_neg]
    rw [hn', Int.cast_neg, Int.cast_neg, neg_mul, neg_mul,
      neg_sub_neg, neg_sub_neg, abs_sub_comm (u : ℝ), abs_sub_comm (v : ℝ)] at H
    exact H
  · rw [abs_of_pos h] at hq'
    have H := ex n.natAbs (by omega) (by omega) u v
    have hn' : (n.natAbs : ℝ) = (n : ℝ) := by
      rw [← Int.cast_natCast, show (n.natAbs : ℤ) = n by omega]
    rwa [hn'] at H

/-- Actual gaps for the two true drifts of the worked example. -/
theorem examplePassage :
    Passage 46 48 51 ((48+1/10000)/46) ((51-1/10000)/46) (3/10000) (1/10) := by
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, ?_⟩
  intro n hn hq u v
  by_contra! h
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  rw [abs_le] at h₁ h₂
  rw [abs_lt] at hq
  have hn' : -(46 : ℝ) < n ∧ (n : ℝ) < 46 := by
    exact_mod_cast (show -(46 : ℤ) < n ∧ n < 46 by omega)
  norm_num at h₁ h₂
  have i : -(5 : ℤ) < 48*n-46*u ∧ 48*n-46*u < 5 := by
    exact_mod_cast (show -(5 : ℝ) < 48*n-46*u ∧ 48*n-46*u < (5 : ℝ) by
      constructor <;> linarith)
  have j : -(5 : ℤ) < 51*n-46*v ∧ 51*n-46*v < 5 := by
    exact_mod_cast (show -(5 : ℝ) < 51*n-46*v ∧ 51*n-46*v < (5 : ℝ) by
      constructor <;> linarith)
  obtain ⟨z, hz⟩ : ∃ z : ℤ, -5 < 5*n-46*z ∧ 5*n-46*z < 5 := ⟨v-n, by omega⟩
  clear j
  have close : -15 < 115*(u-n)-46*z ∧ 115*(u-n)-46*z < 15 := by omega
  have eq : 5*(u-n) = 2*z := by omega
  have center : n = 23*(u-n) := by omega
  have even : u-n = 2 * (z - 2*(u-n)) := by omega
  omega

/-- All five-symbol input triples have the correct comparison trace at 552 marks. -/
theorem fiveTrace {ζ : ℂ} (prim : IsPrimitiveRoot ζ (12*46))
    (A B C : Fin 5 → Fin 5 → ℂ) :
    (∑ i, ∑ j, ∑ v, ∑ w, ∑ k, ∑ u, A i j * B v w * C k u *
        ((∑ h ∈ range (12*46), (ζ ^ residual 46 48 51 i j v w k u)^h) /
          (↑(12*46 : ℕ) : ℂ))) = ∑ i, ∑ j, ∑ k, A i j * B j k * C k i := by
  exact certifiedTrace (D := 12) examplePassage (by norm_num) (by decide)
    (by decide) (by decide) (by norm_num) prim A B C

/-- The comparison with frequencies 46, 48, 51 has a side relation at width six. -/
theorem widthSix : ¬ Clear 6 46 48 51 := by
  intro clear
  have h := clear (-5) 2 (by norm_num) (by norm_num) ⟨-3, by norm_num⟩
  norm_num at h

/-- This particular illegal triangle survives for every primary sampling
density, since the residual vanishes even before reduction. -/
theorem sixthLeak (D : ℕ) (hd : 0 < D) {ζ : ℂ} (prim : IsPrimitiveRoot ζ (D*46)) :
    (∑ h ∈ range (D*46), (ζ ^ residual (s := 6) 46 48 51 4 5 0 2 4 1)^h) /
        (↑(D*46) : ℂ) = 1 := by
  have hz : residual (s := 6) 46 48 51 4 5 0 2 4 1 = 0 := by decide
  rw [filterSum prim, hz, ite_eq_left (dvd_zero _)]
  exact div_self (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.mul_pos hd (by decide))))

end FirstReturnTrace

#print axioms FirstReturnTrace.digitGap
#print axioms FirstReturnTrace.shortMultiple
#print axioms FirstReturnTrace.filterSum
#print axioms FirstReturnTrace.relationReturn
#print axioms FirstReturnTrace.capacity
#print axioms FirstReturnTrace.factor
#print axioms FirstReturnTrace.centered
#print axioms FirstReturnTrace.transfer
#print axioms FirstReturnTrace.noEarly
#print axioms FirstReturnTrace.primitive
#print axioms FirstReturnTrace.certified
#print axioms FirstReturnTrace.signed
#print axioms FirstReturnTrace.cancellation
#print axioms FirstReturnTrace.certifiedTrace
#print axioms FirstReturnTrace.scaledDrift
#print axioms FirstReturnTrace.observedPassage
#print axioms FirstReturnTrace.examplePassage
#print axioms FirstReturnTrace.fiveTrace
#print axioms FirstReturnTrace.widthSix
#print axioms FirstReturnTrace.sixthLeak
