import Mathlib

namespace RayEchoes
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def port (u x : E) : ℝ := inner ℝ u x
def put (u x : E) (s : ℝ) := x + (s - port u x) • u

theorem observe (u x v : E) (s : ℝ) :
    port v (put u x s) = port v x + (s - port u x) * port v u := by
  simp [port, put, inner_add_right, real_inner_smul_right]

theorem overwrite (u x : E) (s : ℝ) (hu : port u u = 1) :
    port u (put u x s) = s := by rw [observe, hu]; ring

theorem restore (u x : E) (s : ℝ) (hu : port u u = 1) :
    put u (put u x s) (port u x) = x := by
  unfold put at *
  change put u x s + (port u x - port u (put u x s)) • u = x
  rw [overwrite u x s hu, show port u x - s = -(s - port u x) by ring, neg_smul]
  unfold put
  abel

theorem energy (u x : E) (s : ℝ) (hu : port u u = 1) :
    port (put u x s) (put u x s) + (port u x)^2 = port x x + s^2 := by
  rw [observe, show port (put u x s) u = port u (put u x s) from real_inner_comm _ _, overwrite u x s hu, show port (put u x s) x = port x (put u x s) from
    real_inner_comm _ _, observe, show port x u = port u x from real_inner_comm _ _]
  ring

theorem residual (u x p : E) (hu : port u u = 1) :
    ‖put u x (port u p) - p‖^2 + (port u (x-p))^2 = ‖x-p‖^2 := by
  have eq : put u x (port u p) - p = put u (x-p) 0 := by
    simp only [put, port, inner_sub_right, zero_sub, neg_sub]
    abel
  rw [eq]
  simpa [port, real_inner_self_eq_norm_sq] using energy u (x-p) 0 hu

def receive (p : E) (l : List E) (x : E) : E :=
  l.foldl (fun y u => put u y (port u p)) x

theorem keep (p v x : E) (l : List E) (h : ∀ u ∈ l, port v u = 0) :
    port v (receive p l x) = port v x := by
  induction l generalizing x with
  | nil => rfl
  | cons u l ih =>
    rw [show receive p (u::l) x = receive p l (put u x (port u p)) from rfl,
      ih _ (fun w hw => h w (by simp [hw])), observe, h u (by simp)]
    ring

theorem learned (p v x : E) (l : List E) (hv : v ∈ l) (hu : port v v = 1)
    (ho : ∀ u ∈ l, u ≠ v → port v u = 0) :
    port v (receive p l x) = port v p := by
  induction l generalizing x with
  | nil => simp at hv
  | cons u l ih =>
    change port v (receive p l (put u x (port u p))) = _
    by_cases h : v ∈ l
    · exact ih _ h (fun w hw => ho w (by simp [hw]))
    · have he : v = u := by simpa [h] using hv
      subst u
      rw [keep p v _ l (fun w hw => ho w (by simp [hw]) (by rintro rfl; contradiction)),
        overwrite _ _ _ hu]

theorem transfer (p x : E) (l : List E)
    (hn : ∀ v ∈ l, port v v = 1)
    (ho : ∀ v ∈ l, ∀ u ∈ l, u ≠ v → port v u = 0)
    (full : ∀ a b : E, (∀ v ∈ l, port v a = port v b) → a = b) :
    receive p l x = p := by
  exact full _ _ (fun v hv => learned p v x l hv (hn v hv) (ho v hv))

theorem progress (p x : E) (l : List E) (hn : ∀ v ∈ l, port v v = 1) :
    ‖receive p l x - p‖^2 < ‖x-p‖^2 ∨
    (receive p l x = x ∧ ∀ v ∈ l, port v x = port v p) := by
  induction l generalizing x with
  | nil => exact Or.inr ⟨rfl, by simp⟩
  | cons u l ih =>
    change ‖receive p l (put u x (port u p)) - p‖^2 < _ ∨
      (receive p l (put u x (port u p)) = x ∧ _)
    have hh := residual u x p (hn u (by simp))
    have hz : port u (x-p) = port u x - port u p := inner_sub_right _ _ _
    rw [hz] at hh
    rcases ih (put u x (port u p)) (fun w hw => hn w (by simp [hw])) with a | ⟨a,b⟩
    · left; nlinarith [sq_nonneg (port u x - port u p)]
    · rw [a]
      by_cases he : port u x = port u p
      · have eq : put u x (port u p) = x := by simp [put, he]
        rw [eq] at b
        exact Or.inr ⟨eq, by simpa using And.intro he b⟩
      · left; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr he)]

end RayEchoes
