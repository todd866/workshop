import Mathlib

namespace RayRatchet

variable {A : Type} {n : ℕ}

def Quiet (f : A → A) (free : A → Prop) (n : ℕ) (x : A) :=
  free x ∧ ∀ k : ℕ, 0 < k → k ≤ n → ¬ free (f^[k] x)

theorem disjoint (f : A → A) (hf : Function.Injective f) (free : A → Prop)
    {i j : ℕ} {x y : A} (hx : Quiet f free n x) (hy : Quiet f free n y)
    (hij : i < j) (hj : j ≤ n) (he : f^[i] x = f^[j] y) : False := by
  have h : x = f^[j-i] y := by
    apply hf.iterate i
    rw [← Function.iterate_add_apply, show i+(j-i) = j by omega]
    exact he
  exact hy.2 (j-i) (by omega) (by omega) (h ▸ hx.1)

theorem pack (f : A → A) (hf : Function.Injective f) (free : A → Prop) :
    Function.Injective (fun a : Fin (n+1) × {x // Quiet f free n x} => f^[a.1.val] a.2.val) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  change f^[i.val] x.val = f^[j.val] y.val at he
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (disjoint f hf free x.property y.property h (by omega) he).elim
  · have eq : i = j := Fin.ext h
    subst j
    exact Prod.ext rfl (Subtype.ext ((hf.iterate i.val) he))
  · exact (disjoint f hf free y.property x.property h (by omega) he.symm).elim

theorem count [Fintype A] (f : A → A) (hf : Function.Injective f) (free : A → Prop)
    [Fintype {x // Quiet f free n x}] :
    (n+1)*Fintype.card {x // Quiet f free n x} ≤ Fintype.card A := by
  simpa using Fintype.card_le_of_injective _ (pack (n := n) f hf free)

theorem shift (x : ℤ) (k : ℕ) : (fun z : ℤ => z+1)^[k] x = x+k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring

theorem ready (k : ℕ) : Quiet (fun z : ℤ => z+1) (· = 0) k 0 := by
  refine ⟨rfl, ?_⟩
  intro i hi _
  rw [shift]
  simp [hi.ne']

theorem reversal {G : Type} [AddCommGroup G] (z a : G) : - (z+a)+a = -z := by abel

theorem ringShift (m k : ℕ) :
    (fun z : ZMod m => z+1)^[k] 0 = (k : ZMod m) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp

theorem ringReady (m : ℕ) (_hm : 0 < m) :
    Quiet (fun z : ZMod m => z+1) (· = 0) (m-1) 0 := by
  refine ⟨rfl, ?_⟩
  intro i hi him
  rw [ringShift]
  change ¬ (i : ZMod m) = 0
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hi (by omega)

theorem returns (m : ℕ) :
    (fun z : ZMod m => z+1)^[m] 0 = 0 := by simp [ringShift]

theorem window (d : ℝ) (h : 0 < d) (h' : d ≤ 1/64) :
    3 < Real.pi/d := by
  rw [lt_div_iff₀ h]
  linarith [Real.pi_gt_three]

end RayRatchet
