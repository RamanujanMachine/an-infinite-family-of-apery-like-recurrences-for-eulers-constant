module

public import ThisWork.SaddleEquation

/-! Eventual holomorphic neighborhoods for the scaled original kernel.
The upper Gamma poles escape to the right. -/

@[expose] public section
namespace ThisWork

open Set Metric Filter

/-- Every fixed disk contained in the slit plane is eventually a holomorphic
domain of the scaled kernel. The upper Gamma poles escape to the right. -/
theorem eventually_differentiableOn_scaled_kernel_ball {r : ℕ} (hr : 0 < r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (b : ℕ) (z : ℝ) (j : ℤ)
    {auxB : ℂ} {δ : ℝ} (hslit : ball auxB δ ⊆ Complex.slitPlane) :
    ∀ᶠ n : ℕ in atTop,
      DifferentiableOn ℂ (fun s => kernel r b A z j n ((largeScale r n : ℂ) * s)) (ball auxB δ) := by
  filter_upwards [eventually_scaled_slit_in_kernelDomain hr hA (‖auxB‖ + δ)] with n hn s hs
  have hnorm : ‖s - auxB‖ < δ := by simpa only [mem_ball, dist_eq_norm] using hs
  have hre : s.re ≤ ‖auxB‖ + δ := by
    linarith [Complex.re_le_norm s, norm_sub_norm_le s auxB]
  exact ((differentiableAt_kernel b z j n (hn s hre (hslit hs))).comp s
    (by fun_prop)).differentiableWithinAt

end ThisWork
