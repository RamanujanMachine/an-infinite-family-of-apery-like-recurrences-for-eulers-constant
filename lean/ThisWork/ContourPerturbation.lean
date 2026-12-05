module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Transfer local contour asymptotics through a uniformly small
multiplicative error. The required absolute integral bound is explicit. -/

@[expose] public section
namespace ThisWork.Analytic

open MeasureTheory Filter
open scoped Topology

/-- A pointwise multiplier estimate controls an integral only after an
absolute integral bound is supplied. -/
theorem integral_multiplier_sub_const_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} {c : ℂ} {ε : ℝ} (hf : Integrable f μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hε : ∀ᵐ x ∂μ, ‖g x - c‖ ≤ ε) :
    ‖(∫ x, f x * g x ∂μ) - c * ∫ x, f x ∂μ‖ ≤ ε * ∫ x, ‖f x‖ ∂μ := by
  rw [← integral_const_mul, ← integral_sub hfg (hf.const_mul c), ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hf.norm.const_mul ε)
  filter_upwards [hε] with x hx
  rw [show f x * g x - c * f x = f x * (g x - c) by ring, norm_mul]
  nlinarith [norm_nonneg (f x)]

theorem integral_multiplier_error_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} {ε : ℝ} (hf : Integrable f μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hε : ∀ᵐ x ∂μ, ‖g x - 1‖ ≤ ε) :
    ‖(∫ x, f x * g x ∂μ) - ∫ x, f x ∂μ‖ ≤ ε * ∫ x, ‖f x‖ ∂μ := by
  simpa only [one_mul] using integral_multiplier_sub_const_le (c := 1) hf hfg hε

end ThisWork.Analytic
