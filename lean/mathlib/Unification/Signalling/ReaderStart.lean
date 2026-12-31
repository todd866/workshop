import Unification.Signalling.ImperfectReset
import Unification.Signalling.SharedReserve

/-! Pay the net heat and operating bill before receiving this round's gain.
All amounts are ensemble means in supply units. -/
namespace Unification.Signalling.ReaderStart
open ImperfectReset

def nextErr (x : Rat) := update (15/16) (1/129) x
def bill (x : Rat) := 5 + 7*(miss x-nextErr x)
def income (x : Rat) := 6-12*miss x
def funds : Nat → Rat → Rat → Prop
  | 0, _, _ => True
  | n+1, x, s => bill x ≤ s ∧ funds n (nextErr x) (s-bill x+income x)

theorem ledger (x : Rat) :
    income x - bill x = surplus 7 x + 7*(nextErr x-x) := by
  unfold income bill surplus PaidContact.net
  grind

def cold : Rat := 1/2
def warm := nextErr cold
def ready := nextErr warm
def threshold : Rat := 149116725/10655744

theorem invariantStep (x s : Rat) (h : x ≤ ready) (paid : bill x ≤ s) :
    nextErr x ≤ ready ∧ bill (nextErr x) ≤ s-bill x+income x := by
  have bound : ready ≤ (123/10000 : Rat) := by decide +kernel
  have low : (122/10000 : Rat) ≤ ready := by decide +kernel
  simp only [bill, income, nextErr, update, miss] at paid ⊢
  grind

theorem renew (n : Nat) (x s : Rat) (h : x ≤ ready) (paid : bill x ≤ s) :
    funds n x s := by
  induction n generalizing x s with
  | zero => trivial
  | succ n ih =>
    have p := invariantStep x s h paid
    exact ⟨paid, ih _ _ p.1 p.2⟩

theorem start (s : Rat) : (∀ n, funds n cold s) ↔ threshold ≤ s := by
  have peak : threshold = bill cold + bill warm - income warm + bill ready := by decide +kernel
  have zero : income cold = 0 := by decide +kernel
  have a : bill cold ≤ threshold := by decide +kernel
  have b : bill cold + bill warm ≤ threshold := by decide +kernel
  constructor
  · intro h
    have p := (h 3).2.2.1
    change bill ready ≤ s-bill cold+income cold-bill warm+income warm at p
    grind
  · intro h n
    match n with
    | 0 => trivial
    | 1 => exact ⟨by grind, trivial⟩
    | n+2 =>
      refine ⟨by grind, ?_, renew n ready _ (by exact Rat.le_refl) ?_⟩
      · change bill warm ≤ s-bill cold+income cold
        grind
      · change bill ready ≤ s-bill cold+income cold-bill warm+income warm
        grind


/-- Thermal preparation alone has the same error law as a first
round at chance. It omits the packet and upkeep of that round. -/
def prepare := 7*(cold-warm)

theorem prepared (s : Rat) :
    (prepare ≤ s ∧ ∀ n, funds n warm (s-prepare)) ↔ threshold ≤ s+5 := by
  rw [← start]
  have price : bill cold = prepare + 5 := by decide +kernel
  have zero : income cold = 0 := by decide +kernel
  have balance : s+5-bill cold+income cold = s-prepare := by grind
  constructor
  · rintro ⟨h, f⟩ (_ | n)
    · trivial
    · rw [funds, balance]
      exact ⟨by grind, f n⟩
  · intro h
    refine ⟨?_, fun n => ?_⟩
    · have p := (h 1).1
      grind
    · rw [← balance]
      exact (h (n+1)).2


/-- Stop the earlier activity after five rounds or after one further
round with both inputs. Pay an additional one-off construction charge. -/
theorem handover (cost : Rat) :
    SharedReserve.step 272000 160000 240000 352000 ∧
    SharedReserve.step 352000 160000 240000 432000 ∧
    ((prepare ≤ 432000/40000-cost ∧
      ∀ n, funds n warm (432000/40000-cost-prepare)) ↔
      cost ≤ 79/5-threshold) := by
  refine ⟨SharedReserve.schedule.2.2.2.2.1, by unfold SharedReserve.step; decide, ?_⟩
  rw [prepared]
  grind

theorem shortfall :
    ¬ (prepare ≤ 352000/40000 ∧ ∀ n, funds n warm (352000/40000-prepare)) ∧
    ¬ (∀ n, funds n cold (432000/40000)) := by
  rw [prepared, start]
  decide +kernel

end Unification.Signalling.ReaderStart
