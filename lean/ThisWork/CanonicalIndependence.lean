module

public import ThisWork.CanonicalGrowth
public import ThisWork.CanonicalSaddles
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Independence of all original Fourier branches in arbitrary rank. -/

@[expose] public section
namespace ThisWork

open Set Filter
open scoped Topology

theorem branch_linearIndependent {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z) (b : ℕ) :
    LinearIndependent ℂ (fun k : Fin r => branchIntegral r b A z (branchLabel r k)) := by
  classical
  let D (i : Fin r) := Classical.choice (branch_saddle_asymptotics hr hA hz i)
  have hζ : Function.Injective (fun i : Fin r =>
      (saddleScale r A z : ℂ) * Phase.rho (branchAngle r i)) := by
    intro i j he
    apply branchRho_injective (by omega : 0 < r)
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (saddleScale_pos hA hz).ne') he
  have hzero : LinearIndependent ℂ (fun i : Fin r => branchIntegral r 0 A z (branchLabel r i)) := by
    apply Analytic.linearIndependent_sequences_of_moment_limits hζ
      (powerMomentTransform r) (fun n i => (D i).normalizer n)
    · exact Filter.eventually_all.mpr (fun i => (D i).eventually_normalizer_ne_zero)
    · exact fun i k => (D i).moments k
  apply linearIndependent_recenter (by omega : 0 < r) hA b z _ hzero

end ThisWork
