module

public import ThisWork.Scales

/-! Polynomial moment bounds under a displacement small compared with the
macroscopic saddle scale. -/

@[expose] public section
namespace ThisWork.Analytic

theorem norm_shifted_scaled_pow_le {R u v : ℝ} (hR : 0 < R) (hv : |v| ≤ R) (k : ℕ) :
    ‖((u : ℂ) + (v : ℂ) * Complex.I) / (R : ℂ)‖ ^ k ≤
      (2 : ℝ) ^ k * (1 + ‖(u : ℂ) / (R : ℂ)‖ ^ k) := by
  let a := ‖(u : ℂ) / (R : ℂ)‖
  have ha : 0 ≤ a := norm_nonneg _
  have harg : ‖((u : ℂ) + (v : ℂ) * Complex.I) / (R : ℂ)‖ ≤ a + 1 := by
    rw [add_div]
    apply (norm_add_le _ _).trans
    apply add_le_add le_rfl
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg hR.le]
    exact (div_le_one hR).mpr hv
  by_cases h : a ≤ 1
  · calc
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ha k])
  · have h1 : 1 ≤ a := le_of_not_ge h
    calc
      _ ≤ (2 * a) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
      _ = 2 ^ k * a ^ k := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith : a ^ k ≤ 1 + a ^ k) (by positivity)

end ThisWork.Analytic
