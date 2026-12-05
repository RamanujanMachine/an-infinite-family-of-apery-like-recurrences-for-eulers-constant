module

public import ThisWork.LateralRealAsymptotics

/-! Positivity on the real model contour converts the shared scalar
Neuschel expansion into the absolute-mass bound used on displaced banks. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric MeasureTheory
open scoped Topology

namespace Analytic

theorem norm_integral_eq_integral_norm_of_nonneg_real {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} {q : X → ℝ}
    (he : ∀ᵐ x ∂μ, f x = (q x : ℂ)) (hq : ∀ᵐ x ∂μ, 0 ≤ q x) :
    ‖∫ x, f x ∂μ‖ = ∫ x, ‖f x‖ ∂μ := by
  calc
    _ = ‖((∫ x, q x ∂μ : ℝ) : ℂ)‖ := by rw [integral_congr_ae he, integral_complex_ofReal]
    _ = ∫ x, q x ∂μ := Complex.norm_of_nonneg (integral_nonneg_of_ae hq)
    _ = _ := integral_congr_ae (by
      filter_upwards [he, hq] with x hx hqx
      rw [hx]
      exact (Complex.norm_of_nonneg hqx).symm)

end Analytic

theorem norm_lateralRealMoment_zero {r : ℕ} {A : Fin (r - 1) → ℝ}
    (hA : ∀ i, 0 < A i) (b : ℕ) (z : ℝ) (n : ℕ) :
    ‖lateralRealMoment r b A z n 0‖ =
      ∫ x in Iic (1 / 2 : ℝ), ‖signedKernel (-1) r b A z 0 n x‖ := by
  simp only [lateralRealMoment, pow_zero, one_mul]
  apply Analytic.norm_integral_eq_integral_norm_of_nonneg_real
    (q := fun x : ℝ => (signedKernel (-1) r b A z 0 n x).re)
  · apply (ae_restrict_mem measurableSet_Iic).mono
    intro x hx
    rw [lateralKernel_ofReal]
    simp only [Complex.ofReal_re]
  · apply (ae_restrict_mem measurableSet_Iic).mono
    intro x hx
    exact (lateralKernel_real_pos hA b z n (show x < 1 by have h : x ≤ 1 / 2 := hx; linarith)).le

namespace LateralLocalData

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

theorem normalized_real_mass_bound (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, ‖D.realNormalizer b n‖ *
      (∫ x in Iic (1 / 2 : ℝ), ‖signedKernel (-1) r b A z 0 (D.localData.index n) x‖) ≤ 2 := by
  have ht := (D.real_normalized_moment_tendsto hr hA hz b 0).norm
  simp only [pow_zero, norm_one] at ht
  filter_upwards [ht.eventually_lt_const (by norm_num : (1 : ℝ) < 2)] with n hn
  rw [norm_mul, norm_lateralRealMoment_zero hA b z (D.localData.index n)] at hn
  exact hn.le

end LateralLocalData
end ThisWork
