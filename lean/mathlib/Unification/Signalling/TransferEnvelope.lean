import Unification.Signalling.TransferConversion

namespace Unification.Signalling.TransferEnvelope

open Lean.Grind Std

universe u

def weight {α : Type u} (e : Int → Rat) (score : α → Int) (i : α) : Rat :=
  e (score i)

def listSum {α : Type u} (f : α → Rat) : List α → Rat
  | [] => 0
  | x :: xs => f x + listSum f xs

def rowSum {α : Type u} (P : α → α → Rat) (states : List α) (i : α) : Rat :=
  listSum (fun j => P i j) states

def incomingFlow {α : Type u} (e : Int → Rat) (score : α → Int)
    (P : α → α → Rat) (states : List α) (i : α) : Rat :=
  listSum (fun j => weight e score j * P j i) states

theorem listSum_congr {α : Type u} (f g : α → Rat) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) :
    listSum f xs = listSum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem listSum_mul_left {α : Type u} (c : Rat) (f : α → Rat) (xs : List α) :
    listSum (fun x => c * f x) xs = c * listSum f xs := by
  induction xs with
  | nil => simp only [listSum]; grind
  | cons x xs ih =>
    simp only [listSum, ih]
    grind

theorem detailed_balance {α : Type u} (e : Int → Rat) (score : α → Int)
    (P : α → α → Rat)
    (he : ∀ u v : Int, e (u + v) = e u * e v)
    (i j : α) (hP : P i j = e (score j - score i) * P j i) :
    weight e score i * P i j = weight e score j * P j i := by
  unfold weight
  have hmul := he (score i) (score j - score i)
  rw [show score i + (score j - score i) = score j by omega] at hmul
  rw [hP, hmul]
  grind

theorem incomingFlow_eq_weight {α : Type u} (e : Int → Rat) (score : α → Int)
    (P : α → α → Rat) (states : List α)
    (he : ∀ u v : Int, e (u + v) = e u * e v)
    (i : α)
    (hP : ∀ j ∈ states, P i j = e (score j - score i) * P j i)
    (hrow : rowSum P states i = 1) :
    incomingFlow e score P states i = weight e score i := by
  unfold incomingFlow
  have hbal :
      listSum (fun j => weight e score j * P j i) states =
      listSum (fun j => weight e score i * P i j) states :=
    listSum_congr
      (fun j => weight e score j * P j i)
      (fun j => weight e score i * P i j)
      states
      (fun j hj => (detailed_balance e score P he i j (hP j hj)).symm)
  rw [hbal, listSum_mul_left (weight e score i) (fun j => P i j) states]
  unfold rowSum at hrow
  rw [hrow]
  grind

theorem stationary_on_states {α : Type u} (e : Int → Rat) (score : α → Int)
    (P : α → α → Rat) (states : List α)
    (he : ∀ u v : Int, e (u + v) = e u * e v)
    (hP : ∀ i ∈ states, ∀ j ∈ states, P i j = e (score j - score i) * P j i)
    (hrows : ∀ i ∈ states, rowSum P states i = 1) :
    ∀ i ∈ states, incomingFlow e score P states i = weight e score i :=
  fun i hi => incomingFlow_eq_weight e score P states he i (hP i hi) (hrows i hi)

end Unification.Signalling.TransferEnvelope
