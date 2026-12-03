module

public import ThisWork.ReflectedMomentConcentration
public import ThisWork.BoundaryFiniteMoments
public import ThisWork.BoundaryMomentBounds

/-! Normalized moment concentration on the fixed auxiliary boundary banks. -/

@[expose] public section
namespace ThisWork

open Set Filter MeasureTheory
open scoped Topology

theorem boundary_bank_power_residual_tendsto {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (half : ℕ) (hrh : r = 2 * half) (k : ℕ) {y : ℝ} (hy : y = 1 ∨ y = -1) :
    Tendsto (fun n =>
      ‖∫ u in Iic (-(6 * (r : ℝ))),
        (normalizedBankPoint r n y u ^ k - (-(saddleScale r A z : ℂ)) ^ k) *
          boundaryKernel r 0 A z n ((u : ℂ) + (y : ℂ) * Complex.I)‖ /
            reflectedRealIntegral r 0 A z n (-(6 * (r : ℝ)))) atTop (𝓝 0) := by
  let L := -(6 * (r : ℝ))
  let C := 2 * Real.pi * Real.exp 1 + Real.pi / 4
  have hL : L ≤ 0 := by dsimp only [L]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hL1 : L < 1 := lt_of_le_of_lt hL zero_lt_one
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hy1 : |y| = 1 := by rcases hy with rfl | rfl <;> norm_num
  obtain ⟨hInt, hlim⟩ := reflected_bank_power_error_tendsto hr hA hz half hrh hL k hy1.le
  apply squeeze_zero' (Eventually.of_forall (fun n => div_nonneg (norm_nonneg _)
    (integral_nonneg (fun _ => norm_nonneg _)))) _
    (by simpa only [mul_zero] using hlim.const_mul C)
  filter_upwards [hInt] with n hn
  have hp := integrableOn_weighted_boundary_horizontal (by omega : 0 < r) hA half hrh
    0 z n k hL1 hy1
  have h0 := integrableOn_weighted_boundary_horizontal (by omega : 0 < r) hA half hrh
    0 z n 0 hL1 hy1
  simp only [Nat.cast_zero, zero_mul, zero_sub] at hp h0
  simp only [pow_zero, one_mul] at h0
  have hf : IntegrableOn (fun u : ℝ =>
      (normalizedBankPoint r n y u ^ k - (-(saddleScale r A z : ℂ)) ^ k) *
        boundaryKernel r 0 A z n ((u : ℂ) + (y : ℂ) * Complex.I)) (Iic L) := by
    change Integrable (fun u : ℝ =>
      (normalizedBankPoint r n y u ^ k - (-(saddleScale r A z : ℂ)) ^ k) *
        boundaryKernel r 0 A z n ((u : ℂ) + (y : ℂ) * Complex.I)) (volume.restrict (Iic L))
    convert (hp.const_mul ((-(largeScale r n : ℂ)) ^ k)⁻¹).sub
      (h0.const_mul ((-(saddleScale r A z : ℂ)) ^ k)) using 1
    funext u
    rw [normalizedBankPoint_pow_eq]
    simp only [Pi.sub_apply]
    ring
  have hb : ‖∫ u in Iic L,
      (normalizedBankPoint r n y u ^ k - (-(saddleScale r A z : ℂ)) ^ k) *
        boundaryKernel r 0 A z n ((u : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      C * (∫ u in Iic L, ‖normalizedBankPoint r n y u ^ k -
        (-(saddleScale r A z : ℂ)) ^ k‖ * ‖reflectedKernel r 0 A z n (u : ℂ)‖) := by
    apply (norm_integral_le_integral_norm _).trans
    rw [← integral_const_mul]
    apply setIntegral_mono_on hf.norm (hn.const_mul C) measurableSet_Iic
    intro u hu
    rw [norm_mul]
    have h := norm_boundaryKernel_fixed_bank_le (by omega : 0 < r) hA 0 z n hu hy
    dsimp only [C]
    nlinarith [mul_le_mul_of_nonneg_left h
      (norm_nonneg (normalizedBankPoint r n y u ^ k - (-(saddleScale r A z : ℂ)) ^ k))]
  have hJ : 0 ≤ reflectedRealIntegral r 0 A z n L := integral_nonneg (fun _ => norm_nonneg _)
  exact (div_le_div_of_nonneg_right hb hJ).trans_eq (by ring)

end ThisWork
