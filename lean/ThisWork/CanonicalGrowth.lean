module

public import ThisWork.SaddleAsymptotics
public import ThisWork.BranchCenterGrowth

/-! The growth estimate for every original branch in every rank at least three. -/

@[expose] public section
namespace ThisWork

open Set Filter
open scoped Topology

theorem branch_hasLogNormGrowth {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b : ℕ) (k : Fin r) :
    HasLogNormGrowth r (commonScale r b A z)
      (-(r : ℝ) * saddleScale r A z * (Phase.rho (branchAngle r k)).re)
      (branchIntegral r b A z (branchLabel r k)) := by
  obtain ⟨D⟩ := branch_saddle_asymptotics hr hA hz k
  have h := D.growth.recenter_branch hr hA hz b
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_assoc] using h

theorem recessive_hasLogNormGrowth {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z) (b : ℕ) :
    HasLogNormGrowth r (commonScale r b A z) (-(r : ℝ) * saddleScale r A z)
      (branchIntegral r b A z 0) := by
  let k : Fin r := ⟨r / 2, by omega⟩
  have h := branch_hasLogNormGrowth hr hA hz b k
  simpa only [k, branchLabel, branchAngle, sub_self, Int.cast_zero, mul_zero, zero_div,
    Phase.rho, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.one_re, mul_one] using h


end ThisWork
