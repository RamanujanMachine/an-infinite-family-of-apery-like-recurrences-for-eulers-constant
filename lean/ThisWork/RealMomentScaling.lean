module

public import ThisWork.HankelScaling

/-! Exact scaling of polynomial moments on a finite real saddle window. -/

@[expose] public section
namespace ThisWork.Analytic

open MeasureTheory

theorem scaled_real_moment_window (F : ℂ → ℂ) {R : ℝ} (hR : 0 < R) (k : ℕ) (a b : ℝ) :
    (∫ x in (R * a)..(R * b), ((x : ℂ) / (R : ℂ)) ^ k * F x) =
      (R : ℂ) * ∫ t in a..b, (t : ℂ) ^ k * F ((R : ℂ) * (t : ℂ)) := by
  let g : ℝ → ℂ := fun x => ((x : ℂ) / (R : ℂ)) ^ k * F x
  have h := intervalIntegral.smul_integral_comp_add_mul g R 0 (a := a) (b := b)
  simpa only [g, zero_add, Complex.ofReal_mul, Complex.real_smul,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')] using h.symm

end ThisWork.Analytic
