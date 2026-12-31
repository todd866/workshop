import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OpenChannelPacking

open Finset

/-- K J K^T on any vector. -/
theorem fastX (a b c d x y : ℝ) :
    -a*(b*x+d*y)+b*(a*x+c*y) = -(a*d-b*c)*y := by ring

theorem fastY (a b c d x y : ℝ) :
    -c*(b*x+d*y)+d*(a*x+c*y) = (a*d-b*c)*x := by ring

/-- For a real square two-dimensional matrix, the adjugate has
    the same squared Frobenius norm. -/
theorem adjugate (a b c d : ℝ) :
    d^2+(-b)^2+(-c)^2+a^2 = a^2+b^2+c^2+d^2 := by ring

/-- The factor from conjugating the deformation cancels the small
    angular factor in elapsed phase. -/
theorem angleCancellation (n det t : ℝ) (hn : 0 < n) (hd : 0 < det) :
    n^2/det * (det/n*t) = n*t := by field_simp

/-- For two columns satisfying the same trace-free linear equation
    their determinant has zero derivative. -/
theorem areaRate (a b c x y z w : ℝ) :
    (a*x+b*y)*w+x*(c*z-a*w)-(c*x-a*y)*z-y*(a*z+b*w) = 0 := by ring

/-- Numerator in the derivative of (B dot Z) / |B|^2 along a streamline,
    with columns B=(x,y) and Z=(z,w). -/
theorem tangentRate (a b c x y z w : ℝ) :
    ((a*x+b*y)*z+(c*x-a*y)*w+x*(a*z+b*w)+y*(c*z-a*w))*(x^2+y^2)
      -2*(x*z+y*w)*(x*(a*x+b*y)+y*(c*x-a*y))
    = (x*w-y*z)*((b+c)*(x^2-y^2)-4*a*x*y) := by ring

theorem tangentDecomposition (x y z w : ℝ) :
    (x*z+y*w)^2+(x*w-y*z)^2 = (x^2+y^2)*(z^2+w^2) := by ring

/-- The normal variation of a Hamiltonian is zero. -/
theorem streamline (x y : ℝ) : -y*x+x*y = 0 := by ring

/-- On each signed branch, one minus the absolute sine
    is at most the squared cosine. -/
theorem branchDistance (s c : ℝ) (hs : 0 ≤ s) (circle : s^2+c^2 = 1) :
    1-s ≤ c^2 := by nlinarith [sq_nonneg c]

/-- At distance h from all formal critical values of sin X + r sin Y,
    the speed cannot be too small, uniformly down to r=0. -/
theorem regularSpeed (h r x y : ℝ)
    (hh : 0 < h) (hu : h ≤ 1) (hr : 0 ≤ r) (hy : y^2 ≤ 1)
    (away : h ≤ x^2+r*y^2) : h^2 ≤ 4*(x^2+(r*y)^2) := by
  by_cases a : h ≤ 2*r
  · have t : h*(r*y^2) ≤ 2*(r*y)^2 := by
      linarith [mul_le_mul_of_nonneg_right a (mul_nonneg hr (sq_nonneg y))]
    have u := mul_le_mul_of_nonneg_right hu (sq_nonneg x)
    nlinarith [mul_le_mul_of_nonneg_left away hh.le, sq_nonneg (r*y)]
  · have v := mul_le_mul_of_nonneg_left hy hr
    nlinarith [sq_nonneg (r*y)]

/-- Critical for the blended comparison. The cutoff derivative sees
    only the difference between the two comparison fields. -/
theorem blendedGradient (mask dm transported dt idle di : ℝ) :
    dm*transported+mask*dt+(-dm)*idle+(1-mask)*di =
    dm*(transported-idle)+mask*dt+(1-mask)*di := by ring

/-- Source error when using full transport on a time block. -/
theorem activeBlock (m load bad : ℝ)
    (amount : load ≤ m) (small : 0 ≤ bad) (budget : m*bad ≤ 1) :
    load*bad ≤ 1 := by nlinarith

/-- Source error when mixing with the unstirred comparison on a
    block of small displacement. -/
theorem quietBlock (weighted displacement : ℝ) (cap : weighted ≤ 1)
    (pos : 0 ≤ displacement) (stop : displacement ≤ 1) :
    weighted*displacement ≤ 1 := by nlinarith

/-- A unit residual load, viscosity and the gradient cost of a
    comparison field. -/
theorem comparisonEnergy (D Y V : ℝ)
    (h : Y^2 ≤ 1+2*Y+V) (k : D ≤ 1+2*Y+V) :
    D ≤ 6+2*V := by
  nlinarith [sq_nonneg (Y-2)]

theorem dissipation (loss err reference : ℝ)
    (splitLoss : loss ≤ 2*err+2*reference) (bound : err ≤ 6+2*reference) :
    loss ≤ 12+6*reference := by linarith

/-- Squared amplitude integral bound on a block of length at most M. -/
theorem block (length M mass energy : ℝ)
    (h : 0 ≤ length) (hm : length ≤ M) (he : 0 ≤ energy)
    (cs : mass^2 ≤ length*energy) :
    length*mass^2 ≤ M^2*energy := by
  linarith [mul_le_mul_of_nonneg_left cs h,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h hm 2) he]

/-- The cutoff width is m^(-4). Its inverse fourth power combined
    with the block m^4 costs m^20. -/
theorem cutoffCost (m : ℝ) : m^4*(m^4)^4 = m^20 := by ring

theorem optimize (m T : ℝ) (hm : 0 < m) (ht : T = m^21) :
    m^20/T = 1/m := by
  rw [ht]
  field_simp

theorem horizontalLoss (initial final loss : ℝ)
    (balance : final-initial = -loss) (cap : initial ≤ 1/2)
    (pos : 0 ≤ final) : loss ≤ 1/2 := by linarith

/-- Writing R = r^168, T = r^42 and S = r^84, the record
    ceiling loses a factor r. -/
theorem countPower (r : ℝ) (hr : 0 < r) :
    r^84 * r^42/r = r^125 := by
  field_simp

theorem jointLeak (k cover leak r C : ℝ)
    (hk : 0 < k) (hr : 0 < r) (lower : k ≤ 4*cover*(1+leak))
    (cap : cover*r ≤ C*k) (nonneg : 0 ≤ leak) :
    r ≤ 4*C*(1+leak) := by
  apply le_of_mul_le_mul_left _ hk
  linarith [mul_le_mul_of_nonneg_right lower hr.le,
    mul_le_mul_of_nonneg_right cap (show 0 ≤ 1+leak by linarith)]

/-- Blending stationary and transported
    inputs leaves the source unchanged. -/
theorem sourceSplit (mask f : ℝ) : mask*f+(1-mask)*f = f := by ring

/-- Volume summation after charging every time interval only once. -/
theorem sumCost {ι : Type*} (I : Finset ι) (D G : ι → ℝ)
    (charge : ∀ i ∈ I, D i ≤ 12+6*G i) :
    ∑ i ∈ I, D i ≤ 12*(I.card : ℝ)+6*∑ i ∈ I, G i := by
  have h := Finset.sum_le_sum charge
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
  linarith

/-- Recomputing the scalar amplitude by projection never increases
    the mean square horizontal mismatch. -/
theorem projection (energy corr norm A trial : ℝ)
    (floor : 0 ≤ norm) (choice : corr = A*norm) :
    energy-2*A*corr+A^2*norm ≤ energy-2*trial*corr+trial^2*norm := by
  rw [choice]
  linarith [mul_nonneg floor (sq_nonneg (trial-A))]

/-- Projecting at fixed wave number costs a factor of at most two
    in the squared horizontal gradient bound when the norm floor holds. -/
theorem projectedLoss (gradient amp n norm : ℝ) (floor : 1/2 ≤ norm)
    (budget : (n*amp)^2*norm ≤ gradient) : (n*amp)^2 ≤ 2*gradient := by
  linarith [mul_le_mul_of_nonneg_right floor (sq_nonneg (n*amp))]

/-- The extra blocks charged to horizontal mismatch fit the same scale. -/
theorem residualScale (m d : ℝ) (hm : 1 ≤ m) (hd : 0 ≤ d)
    (small : m^21*d ≤ 1) : m^10*d ≤ 1/m := by
  rw [le_div_iff₀ (by linarith : 0 < m)]
  have h : m^11 ≤ m^21 := pow_le_pow_right₀ hm (by norm_num)
  linarith [mul_le_mul_of_nonneg_right h hd]

theorem referenceScale (m d : ℝ) (hm : 0 < m)
    (small : m^21*d ≤ 1) : m^20*d ≤ 1/m := by
  rw [le_div_iff₀ hm]
  linarith

/-- Sustained vertical loss forces either a large additional cost
    or sufficiently many template changes. -/
theorem switchCost (loss other count length C : ℝ)
    (cost : length*loss ≤ length*other+C*count)
    (gap : 2*other ≤ loss) (ht : 0 ≤ length) :
    length*loss ≤ 2*C*count := by
  linarith [mul_le_mul_of_nonneg_left gap ht]

end OpenChannelPacking

#print axioms OpenChannelPacking.fastX
#print axioms OpenChannelPacking.fastY
#print axioms OpenChannelPacking.adjugate
#print axioms OpenChannelPacking.angleCancellation
#print axioms OpenChannelPacking.areaRate
#print axioms OpenChannelPacking.tangentRate
#print axioms OpenChannelPacking.tangentDecomposition
#print axioms OpenChannelPacking.streamline
#print axioms OpenChannelPacking.branchDistance
#print axioms OpenChannelPacking.regularSpeed
#print axioms OpenChannelPacking.blendedGradient
#print axioms OpenChannelPacking.activeBlock
#print axioms OpenChannelPacking.quietBlock
#print axioms OpenChannelPacking.comparisonEnergy
#print axioms OpenChannelPacking.dissipation
#print axioms OpenChannelPacking.block
#print axioms OpenChannelPacking.cutoffCost
#print axioms OpenChannelPacking.optimize
#print axioms OpenChannelPacking.horizontalLoss
#print axioms OpenChannelPacking.countPower
#print axioms OpenChannelPacking.jointLeak
#print axioms OpenChannelPacking.sourceSplit
#print axioms OpenChannelPacking.sumCost
#print axioms OpenChannelPacking.projection
#print axioms OpenChannelPacking.projectedLoss
#print axioms OpenChannelPacking.residualScale
#print axioms OpenChannelPacking.referenceScale
#print axioms OpenChannelPacking.switchCost
