import Mathlib

namespace ShellStride

/-- All successful paths, recorded by the number of equal adjacent strides.
    The sentinel previous stride 0 cannot be sampled. -/
def paths (k : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, _ => [0]
  | r+1, x, last, seen => (List.range (k-1)).flatMap fun i =>
    let d := i+1
    let y := (x+d)%k
    if y ∈ seen then [] else
      (paths k r y d (y::seen)).map fun j => if d = last then j+1 else j

def hist (k : ℕ) : List ℕ :=
  let xs := paths k (k-1) 0 0 [0]
  (List.range (k-1)).map fun j => xs.count j

set_option maxRecDepth 4096 in
theorem four : hist 4 = [4,0,2] := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem five : hist 5 = [8,12,0,4] := by decide

theorem primeOrbit (k : ℕ) [Fact (Nat.Prime k)] (d : ZMod k) (h : d ≠ 0) :
    Function.Bijective (fun i : ZMod k => i*d) := by
  exact Finite.injective_iff_bijective.mp (fun _ _ e => mul_right_cancel₀ h e)

theorem brokenOrbit :
    ¬ Function.Injective (fun i : ZMod 4 => i*2) := by
  intro h
  exact (show (0 : ZMod 4) ≠ 2 by decide) (h (show (0 : ZMod 4)*2 = 2*2 by decide))

noncomputable section

def weight (m : ℕ) (p : ℝ) (xs : List ℕ) : ℝ :=
  ((xs.zipIdx.map fun t => (t.1:ℝ)*(1+(m-1:ℕ)*p)^t.2 *
    (1-p)^(m-1-t.2)).sum) / (m:ℝ)^m

/-- k=m+1, H=4 for both teams. Full cancellation and retries. -/
def rate (m : ℕ) (p : ℝ) :=
  (((m:ℝ)+1)*(m+2)-2*4) * weight m p (hist (m+1)) /
    (1+1/20+1/((m:ℝ)+1))

theorem rates (p : ℝ) :
    rate 3 p = (80/39)*(1+2*p^2) ∧
    rate 4 p = (33+33*p+99*p^2+187*p^3)/20 := by
  unfold rate
  rw [show 3+1 = (4:ℕ) by rfl, four, show 4+1 = (5:ℕ) by rfl, five]
  constructor <;> norm_num [weight, List.zipIdx] <;> ring

def gap (p : ℝ) := rate 4 p - rate 3 p

theorem cubic (p : ℝ) :
    gap p = (-313+1287*p+661*p^2+7293*p^3)/780 := by
  rw [gap,(rates p).1,(rates p).2]
  ring

theorem increasing : StrictMonoOn gap (Set.Ici 0) := by
  intro x hx y _ h
  rw [cubic,cubic]
  have a : 0 ≤ x := hx
  have b := pow_le_pow_left₀ a h.le 2
  have c := pow_le_pow_left₀ a h.le 3
  linarith

theorem crossover : ∃ p ∈ Set.Ioo (187/1000:ℝ) (188/1000),
    gap p = 0 ∧ ∀ q : ℝ, 0 ≤ q → (gap q > 0 ↔ p < q) ∧ (gap q < 0 ↔ q < p) := by
  have hc : Continuous gap := by
    simp_rw [funext cubic]
    fun_prop
  obtain ⟨p,hp,h⟩ := intermediate_value_Ioo (a := (187/1000:ℝ)) (b := 188/1000)
    (by norm_num) hc.continuousOn (show (0:ℝ) ∈ Set.Ioo _ _ by
      rw [Set.mem_Ioo,cubic,cubic]; norm_num)
  refine ⟨p,hp,h,?_⟩
  intro q hq
  have h0 : p ∈ Set.Ici (0:ℝ) := le_trans (by norm_num) hp.1.le
  exact ⟨by simpa [h] using increasing.lt_iff_lt h0 (show q ∈ Set.Ici (0:ℝ) from hq),
    by simpa [h] using increasing.lt_iff_lt (show q ∈ Set.Ici (0:ℝ) from hq) h0⟩

/-- Competition under a common positive resource normalization. -/
theorem share (x y a b : ℝ) (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) :
    x/(x+y) < x*a/(x*a+y*b) ↔ b < a := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra! e
    nlinarith [mul_le_mul_of_nonneg_left e (show 0 ≤ x*y by positivity)]
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h (show 0 < x*y by positivity)]

theorem selection :
    ∃ p ∈ Set.Ioo (187/1000:ℝ) (188/1000), ∀ q ∈ Set.Icc (0:ℝ) 1,
      ∀ x y : ℝ, 0 < x → 0 < y →
        (x/(x+y) < x*rate 4 q/(x*rate 4 q+y*rate 3 q) ↔ p < q) := by
  obtain ⟨p,hp,_,h⟩ := crossover
  refine ⟨p,hp,?_⟩
  intro q hq x y hx hy
  have h0 := hq.1
  have a : 0 < rate 4 q := by rw [(rates q).2]; positivity
  have b : 0 < rate 3 q := by rw [(rates q).1]; positivity
  rw [share x y _ _ hx hy a b]
  simpa [gap,sub_pos] using (h q h0).1

end
end ShellStride
