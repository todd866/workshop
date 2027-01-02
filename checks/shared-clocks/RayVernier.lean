import Mathlib

namespace RayVernier

theorem common (a b x : ℝ) : (b+x)-(a+x)=b-a := by ring

theorem reversal (a b : ℝ) : |a-b| = |b-a| := abs_sub_comm a b

theorem slow (d p : ℝ) (hd : |d| ≤ 2/1000000) (hp : 3 ≤ p) :
    940 * 30 * |d| < 2*p/100 := by linarith

theorem distinct {a b r n : ℝ} (ha : |a| ≤ 1/100) (hb : |b| ≤ 1/100)
    (hr : 1/50 < |r-n|) (h : r-n = a-b) : False := by
  rw [h] at hr
  linarith [abs_sub a b]

theorem spacing {r x : ℝ} (hl : 1/9 ≤ r) (hu : r ≤ 1/5)
    (hx : 1 ≤ x) (hm : x ≤ 4) : 1/50 < x*r ∧ x*r < 1-1/50 := by
  constructor <;> nlinarith

abbrev Grid := Fin 4 → Fin 5

theorem open_slot (bad : Fin 4 → Grid → Prop)
    (unique : ∀ i x y, bad i x → bad i y → (∀ j, j ≠ i → x j = y j) → x = y) :
    ∃ x, ∀ i, ¬bad i x := by
  classical
  by_contra! h
  choose who hw using h
  let code : Grid → Fin 4 × (Fin 3 → Fin 5) :=
    fun x => (who x, fun k => x ((who x).succAbove k))
  have inj : Function.Injective code := by
    intro x y he
    have hi : who x = who y := congrArg Prod.fst he
    have hy := hw y
    rw [← hi] at hy
    apply unique (who x) x y (hw x) hy
    intro j hj
    have cover : ∀ i l : Fin 4, l ≠ i → ∃ k : Fin 3, i.succAbove k = l := by decide
    obtain ⟨k,hk⟩ := cover (who x) j hj
    have eq : x ((who x).succAbove k) = y ((who y).succAbove k) :=
      congrArg (fun z : Fin 4 × (Fin 3 → Fin 5) => z.2 k) he
    rwa [← hi, hk] at eq
  have := Fintype.card_le_of_injective code inj
  simp [Grid] at this

end RayVernier
