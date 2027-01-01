import Mathlib

/-! Independent contacts, two-edit access and demographic bounds in SHEAR_RELAY.md.
The transport and stopped-process arguments are in the note. -/
namespace ShearRelay

abbrev Form := Nat × Nat

def polar (x : Nat) : Int := if x = 0 then 0 else if x ≤ 6 then 1 else -1
def charge (x : Form) := polar x.1 + polar x.2
def target (x : Form) : Bool := x == (1,10) || x == (10,1)
def forms : List Form := (List.range 13).flatMap fun i => (List.range 13).map (i, ·)
def edits (x : Form) : List Form := ((List.range 13).map (·, x.2)) ++
  (List.range 13).map (x.1, ·)

set_option maxRecDepth 4096 in
theorem count : forms.length = 169 ∧
    (forms.filter (fun x => charge x == 0)).length = 73 ∧
    (forms.filter target).length = 2 := by decide

theorem empty : (edits (0,0)).all (fun x => x == (0,0) || charge x != 0) = true := by decide

theorem path (x : Form) : (1,x.2) ∈ edits x ∧ (1,10) ∈ edits (1,x.2) := by
  constructor
  · apply List.mem_append_left
    exact List.mem_map.mpr ⟨1, by decide, rfl⟩
  · apply List.mem_append_right
    exact List.mem_map.mpr ⟨10, by decide, rfl⟩

set_option maxHeartbeats 800000 in
theorem rescue : forms.all (fun x => (edits x).any (fun y => charge y == 0)) = true := by
  decide

noncomputable section

-- Reflection along (p,q,w-1). Output coordinate three reads the chosen row.
def refl (p q w x y z : ℝ) :=
  let k := (p*x+q*y+(w-1)*z)/(1-w)
  (x-p*k,y-q*k,z-(w-1)*k)

theorem readout (p q w x y z : ℝ) (hw : w ≠ 1) :
    (refl p q w x y z).2.2=p*x+q*y+w*z := by
  have h : 1-w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  dsimp [refl]
  field_simp
  ring

theorem dot_flip (p q w x y z : ℝ) (hw : w ≠ 1) (hn : p^2+q^2+w^2=1) :
    let v := refl p q w x y z
    p*v.1+q*v.2.1+(w-1)*v.2.2 = -(p*x+q*y+(w-1)*z) := by
  have h : 1-w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  dsimp [refl]
  field_simp
  linear_combination -(p*x+q*y+(w-1)*z)*hn

theorem inverse (p q w x y z : ℝ) (hw : w ≠ 1) (hn : p^2+q^2+w^2=1) :
    let v := refl p q w x y z
    refl p q w v.1 v.2.1 v.2.2=(x,y,z) := by
  intro v
  unfold refl
  rw [show p*v.1+q*v.2.1+(w-1)*v.2.2 = -(p*x+q*y+(w-1)*z) from dot_flip p q w x y z hw hn]
  dsimp [v,refl]
  apply Prod.ext
  · dsimp; ring
  · apply Prod.ext <;> dsimp <;> ring

theorem norm (p q w x y z : ℝ) (hw : w ≠ 1) (hn : p^2+q^2+w^2=1) :
    let v := refl p q w x y z
    v.1^2+v.2.1^2+v.2.2^2 = x^2+y^2+z^2 := by
  have h : 1-w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  dsimp [refl]
  field_simp
  linear_combination (p*x+q*y+(w-1)*z)^2*hn

theorem shared_margin (p u : ℝ) (hp : 10/11 ≤ p) (hu : u ≤ 1/90000) :
    1/1000 ≤ (p-u)*(29/10000) - u*10 - 12/10000 := by linarith

theorem private_loss (d b : ℝ) (hd : 1/32 ≤ |d|) (hb : 9/500 ≤ b) :
    1/60000 ≤ b*d^2 := by
  have a : (1/32:ℝ)^2 ≤ d^2 := by nlinarith [sq_abs d]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg d)]

theorem bias (p q s : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hq : p*(1+s) ≤ q*(1+s*p)) :
    s/2*p*(1-p) ≤ q-p := by
  have h : 0 ≤ 1-p := by linarith
  have g := mul_nonneg hs (mul_nonneg hp h)
  have n : q-p ≥ 0 := by
    by_contra! e
    nlinarith [mul_nonneg (sub_nonneg.mpr e.le) (mul_nonneg hs hp)]
  nlinarith [mul_nonneg (show 0 ≤ 1-s*p by nlinarith) n]

theorem keep (p q s m : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 3/4)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hm : m ≤ s/32)
    (hq : s/2*p*(1-p) ≤ q-p) :
    s/4*p*(1-p) ≤ (1-m)*q-p := by
  have a : 0 ≤ s*p := mul_nonneg hs hp
  have b := mul_nonneg (show 0 ≤ 1-m by linarith) (sub_nonneg.mpr hq)
  have g := mul_nonneg (show 0 ≤ 1/4-m/2-1/8 by linarith)
    (mul_nonneg a (show 0 ≤ 1-p by linarith))
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) hp, mul_nonneg a (sub_nonneg.mpr hp')]

theorem bad_offspring (p q b m : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hb : 0 ≤ b) (hm' : m ≤ 1/8) (small : m ≤ b*p/8)
    (hq : b/2*p*(1-p) ≤ p-q) :
    b/4*p*(1-p)+m*p/26 ≤ p-((1-m/26)*q+m*(1-q)) := by
  have h := mul_nonneg (show 0 ≤ 1-m/26-m by linarith) (sub_nonneg.mpr hq)
  have g := mul_nonneg (show 0 ≤ (1-m/26-m)/2-3/8 by linarith)
    (mul_nonneg (mul_nonneg hb hp) (sub_nonneg.mpr hp'))
  nlinarith [mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr hp')]

theorem odds (p q d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (g : d*p*(1-p) ≤ q-p) :
    (1-q)*p ≤ (1-d/2)*(q*(1-p)) := by
  have a := mul_nonneg hd (mul_nonneg hp (sub_nonneg.mpr hp'))
  have c : 0 ≤ q-p := by linarith
  have v := mul_nonneg hd (mul_nonneg c hp)
  nlinarith [mul_nonneg (sub_nonneg.mpr hd') c]

theorem up_exponential (r up down : ℝ) (hr : 0 < r) (hl : r ≤ 1)
    (h : down ≤ r*up) :
    up*r + down/r + (1-up-down) ≤ 1 := by
  rw [← le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hr]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)]

theorem two_births (m M : ℝ) (hM : 0 < M) :
    m/26 * (1/(32*M)) * (m/26) = m^2/(21632*M) := by
  field_simp
  ring

theorem drift_floor (s m p M : ℝ) (hM : 1 ≤ M) (hm : 0 ≤ m)
    (hs : m ≤ s/32) (hm' : m ≤ 1) (hp : 1/M ≤ p) (hu : p ≤ 3/4) :
    m^2/(21632*M) ≤ s/4*p*(1-p) := by
  have d : 0 < M := by linarith
  have n : 0 ≤ s := by linarith
  rw [div_le_iff₀ d] at hp
  rw [div_le_iff₀ (by positivity : 0 < 21632*M)]
  have z := mul_nonneg n (sub_nonneg.mpr hp)
  have k := mul_nonneg (mul_nonneg n (show 0 ≤ p*M by linarith)) (sub_nonneg.mpr hu)
  nlinarith

theorem return_floor (p m a b : ℝ) (hp : a/2 ≤ p) (hu : p ≤ 1)
    (ha : 0 ≤ a) (hm : 0 ≤ m) (hb : 0 ≤ b) :
    m*a/52 ≤ b/4*p*(1-p)+m*p/26 := by
  nlinarith [mul_nonneg hm (sub_nonneg.mpr hp),
    mul_nonneg (mul_nonneg hb (show 0 ≤ p by linarith)) (sub_nonneg.mpr hu)]

theorem accumulated (N : ℕ) (v p : ℕ → ℝ) (d B : ℝ)
    (h : ∀ i, d*p i ≤ v (i+1)-v i) (lo : 0 ≤ v 0) (hi : v N ≤ B) :
    d*(∑ i ∈ Finset.range N, p i) ≤ B := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range N, (v (i+1)-v i) :=
      Finset.sum_le_sum fun i _ => h i
    _ = v N-v 0 := Finset.sum_range_sub v N
    _ ≤ _ := by linarith

theorem error_sign (x y t : ℝ) (ht : 0 < t) (hy : t ≤ |x+y|) :
    t^2 ≤ (x+y)^2 := by nlinarith [sq_abs (x+y)]

end
end ShearRelay
