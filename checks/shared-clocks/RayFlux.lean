import Mathlib

/-! RayFlux. Check discounted first-return certificates on a triangular array.
See CLOCK_RAY_FLUX.md for the model and the probability argument. -/
namespace RayFlux

def localNine : List (List ℕ) := [[1000000, 678990, 601651, 568436, 549584, 537021, 527762, 520465, 514438, 509293], [619887, 569234, 546143, 532360, 522784, 515479, 509554, 504541, 500131], [545489, 529153, 518864, 511399, 505502, 500582, 496320, 492470], [516077, 508203, 502234, 497354, 493170, 489462, 486041], [499718, 494811, 490667, 487024, 483725, 480633], [488769, 485157, 481911, 478923, 476080], [480603, 477647, 474892, 472242], [474086, 471498, 469000], [468645, 466263], [463958]]
def pooledNine : List (List ℕ) := [[1000000, 639503, 556839, 522615, 503718, 491402, 482499, 475608, 470022, 465322], [586514, 529630, 504717, 490311, 480565, 473304, 467545, 462794, 458962], [508804, 490493, 479373, 471553, 465546, 460665, 456566, 453371], [479136, 470417, 464039, 458988, 454787, 451195, 448456], [463061, 457760, 453436, 449757, 446577, 444144], [452503, 448730, 445451, 442558, 440343], [444739, 441765, 439096, 436990], [438612, 436114, 434049], [433546, 431471], [429211]]
def ten : List (List ℕ) := [[1000000, 654096, 571695, 536662, 516934, 503855, 494238, 486656, 480378, 475000, 470250], [588099, 535331, 511552, 497469, 487724, 480295, 474257, 469128, 464648, 461027], [509271, 492804, 482510, 475061, 469170, 464237, 459948, 456127, 453253], [478613, 470877, 465019, 460215, 456076, 452402, 449197, 446764], [461730, 456980, 452949, 449382, 446153, 443366, 441242], [450489, 447010, 443857, 440948, 438399, 436474], [442125, 439273, 436593, 434156, 432335], [435453, 432945, 430554, 428745], [429879, 427585, 425661], [425072, 423061], [420822]]

def readV (v : List (List ℕ)) (i j : ℕ) := (v.getD i []).getD j 0

/-- Quantities a,b,c are three times the continuation values after choosing
an even, single-tie or triple-tie group. A missing neighbor has weight zero. -/
def test (v : List (List ℕ)) (lower : Bool) (m i j r x y z : ℕ) : Bool :=
  let k := m-i-j
  let a := 2*readV v (i+1) j + readV v i (j+1)
  let b := 3*readV v (i-1) j
  let c := 3*readV v i (j-1)
  let q := k*x+i*y+j*z
  let lhs := 30000*m*q*readV v i j
  let rhs := 99 * (r*m*(k*x*a+i*y*b+j*z*c) + (100-r)*q*(k*a+i*b+j*c))
  if lower then decide (lhs ≤ rhs) else decide (rhs ≤ lhs)

def valid (v : List (List ℕ)) (lower : Bool) (m left right : ℕ) : Bool :=
  readV v 0 0 == 1000000 &&
  (List.range (m+1)).all fun i =>
    (List.range (m+1-i)).all fun j =>
      readV v i j > 0 && readV v i j ≤ 1000000 &&
      (i+j == 0 || [left,right].all fun r =>
        [999,1026].all fun x => [1665,1685].all fun y => [2999,3001].all fun z =>
          test v lower m i j r x y z)

def start (v : List (List ℕ)) : ℕ := 99*(2*readV v 1 0 + readV v 0 1)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
theorem strong : valid localNine true 9 90 100 = true ∧
    633*300000 < start localNine := by decide +kernel

theorem weak : valid pooledNine false 9 0 75 = true ∧
    start pooledNine < 605*300000 := by decide +kernel

theorem noTen : valid ten false 10 0 100 = true ∧
    start ten < 605*300000 := by decide +kernel

theorem segment (a b x l h : ℝ) (hl : l ≤ x) (hh : x ≤ h)
    (p : 0 ≤ a*l+b) (q : 0 ≤ a*h+b) : 0 ≤ a*x+b := by
  rcases le_total 0 a with ha | ha
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hl)]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr hh)]

theorem edge (a b c t u : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (hu : 0 < u) :
    (t*c/a)*(a/(3*t)) = (u*c/b)*(b/(3*u)) := by
  field_simp

theorem receiver (p q b : ℝ) (hp : 3569/100 ≤ p) (hp' : p ≤ 357/10)
    (hb : 4153/100 ≤ b) (hb' : b ≤ 4158/100) :
    (q ≤ 1026/1000 → b ≤ p+9-3*q) ∧
    (10656/10000 ≤ q → p+9-3*q < b) := by
  constructor <;> intro <;> linarith

theorem power :
    let s : ℚ := 14560/31
    let lo := s-64-30/31^2
    let hi := s-64
    3569/100 < (11/125)*lo ∧ (11/125)*hi < 357/10 ∧
    1651/1000 < (239/125)*lo/s ∧ (239/125)*hi/s < 1652/1000 := by norm_num

theorem horizon : (99:ℕ)^320 * 1000 < 41*100^320 := by decide +kernel

theorem finite (f p r : ℝ) (hf : 633/1000 ≤ f)
    (hp : f ≤ p + 41/1000*(1-p)) (hr : 1651/1000 ≤ r) :
    101/100 < p*r := by
  have h : 617/1000 < p := by linarith
  nlinarith [mul_le_mul h.le hr (by norm_num) (by linarith : 0 ≤ p)]

theorem extinct (p r : ℝ) (hp : p ≤ 605/1000) (hr : r ≤ 1652/1000)
    (hn : 0 ≤ r) : p*r < 1 := by
  nlinarith [mul_le_mul hp hr hn (by norm_num)]

theorem anySeed :
    localNine.all (fun row => row.all fun a => decide (463000 ≤ a)) = true := by
  decide +kernel

theorem seedBudget (f p : ℝ) (hf : 463/1000 ≤ f)
    (hp : f ≤ p + 41/1000*(1-p)) : 44/100 < p := by linarith

theorem founder :
    let two : ℚ := 1-(1-(1651/2000)*(4/100))^2
    4/100 < 617/1000*two ∧ 28/1000 < 44/100*two := by norm_num

theorem crowded :
    let two : ℚ := 1-(1-(1651/2000)*(99/100)*(1/100))^2
    1/100 < 617/1000*two ∧ 7/1000 < 44/100*two := by norm_num

theorem spread :
    let bound : ℚ := (1026/999)^9 * 1652/1651 / (617/1000) / 3^9
    bound < 1/8192 ∧ 2^9 * bound < 1/16 := by norm_num

end RayFlux
