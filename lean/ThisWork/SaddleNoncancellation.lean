module

public import ThisWork.SaddleAsymptotics
public import ThisWork.CanonicalSaddles
public import ThisWork.CenterNoncancellation

/-! One Vandermonde noncancellation bound for all original saddle branches. -/

@[expose] public section
namespace ThisWork

open Set Filter
open scoped Topology

theorem canonical_zeroCenter_noncancellation {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z) :
    ∃ K > 0, ∀ᶠ n : ℕ in atTop, ∀ a : Fin r → ℂ, ∀ j : Fin r,
      ‖a j‖ * ‖branchIntegral r 0 A z (branchLabel r j) n‖ ≤
        K * (n : ℝ) ^ (r - 1) * ‖∑ i, a i • branchIntegral r 0 A z (branchLabel r i) n‖ := by
  classical
  let D (i : Fin r) := Classical.choice (branch_saddle_asymptotics hr hA hz i)
  let b : ℕ → Fin r → ℂ := fun n i => (D i).normalizer n
  have hζ : Function.Injective (fun i : Fin r => (saddleScale r A z : ℂ) * Phase.rho (branchAngle r i)) := by
    intro i k hik
    apply branchRho_injective (by omega : 0 < r)
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (saddleScale_pos hA hz).ne') hik
  have hb : ∀ᶠ n : ℕ in atTop, ∀ i, b n i ≠ 0 :=
    Filter.eventually_all.mpr (fun i => (D i).eventually_normalizer_ne_zero)
  exact powerMoment_noncancellation hr le_rfl hζ b hb (fun i k => (D i).moments k)


theorem canonical_noncancellation {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z) (b : ℕ) :
    ∃ K > 0, ∀ᶠ n : ℕ in atTop, ∀ a : Fin r → ℂ, ∀ j : Fin r,
      ‖a j‖ * ‖branchIntegral r b A z (branchLabel r j) n‖ ≤
        K * (n : ℝ) ^ (3 * (r - 1)) *
          ‖∑ i, a i • branchIntegral r b A z (branchLabel r i) n‖ := by
  exact noncancellation_recenter hr hA b (branchLabel r)
    (canonical_zeroCenter_noncancellation hr hA hz)

end ThisWork
