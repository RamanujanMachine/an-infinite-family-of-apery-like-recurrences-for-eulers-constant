module

public import ThisWork.ReflectedIntegralLower
public import ThisWork.ReflectedIntegralUpper
public import ThisWork.TiltConcentration

/-! Scalar reflected growth under positive exponential tilts of `z`. -/

@[expose] public section
namespace ThisWork

open Set Filter MeasureTheory
open scoped Topology

theorem saddleScale_mul_exp {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ}
    (hA : ∀ i, 0 < A i) (hz : 0 < z) (t : ℝ) :
    saddleScale r A (z * Real.exp t) = saddleScale r A z * Real.exp (t / r) := by
  have hp : 0 < ∏ i, A i := Finset.prod_pos (fun i _ => hA i)
  unfold saddleScale
  rw [← mul_assoc, Real.mul_rpow (mul_pos hp hz).le (Real.exp_pos t).le,
    Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp]
  congr 2
  ring

theorem reflectedRealIntegral_hasLogNormGrowth {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z L : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (half : ℕ) (hrh : r = 2 * half) (hL : L < 1) :
    HasLogNormGrowth r (gammaScale r A) ((r : ℝ) * saddleScale r A z)
      (fun n => reflectedRealIntegral r 0 A z n L) := by
  obtain ⟨C, hC, hlo⟩ := reflectedRealIntegral_lower hr hA hz half hrh hL 0
  obtain ⟨D, hD, hhi⟩ := reflectedRealIntegral_upper hr hA hz half hrh hL 0
  refine ⟨C + D, by positivity, ?_⟩
  filter_upwards [hlo, hhi] with n hnL hnU
  simp only [commonScale, Nat.zero_mul, pow_zero, mul_one] at hnL hnU
  have hp := (mul_pos (gammaScale_pos hA n) (Real.exp_pos _)).trans_le hnL
  have hl := Real.log_le_log (mul_pos (gammaScale_pos hA n) (Real.exp_pos _)) hnL
  have hu := Real.log_le_log hp hnU
  rw [Real.log_mul (gammaScale_pos hA n).ne' (Real.exp_ne_zero _), Real.log_exp] at hl hu
  simp only [Real.norm_eq_abs, abs_of_pos hp]
  have hE : 0 ≤ largeScale r n * smallParameter r n :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  refine ⟨hp, abs_le.mpr ⟨?_, ?_⟩⟩ <;> nlinarith [mul_nonneg hC hE, mul_nonneg hD hE]

theorem reflectedKernel_tilt (r : ℕ) (A : Fin (r - 1) → ℝ)
    {z : ℝ} (hz : 0 < z) (t : ℝ) (n : ℕ) (x : ℂ) :
    reflectedKernel r 0 A (z * Real.exp t) n x =
      Complex.exp (-(t : ℂ) * x) * reflectedKernel r 0 A z n x := by
  unfold reflectedKernel
  rw [Real.log_mul hz.ne' (Real.exp_ne_zero _), Real.log_exp]
  push_cast
  simp only [zero_mul, zero_sub]
  rw [show ((Real.log z : ℂ) + t) * -x =
    -(t : ℂ) * x + (Real.log z : ℂ) * -x by ring, Complex.exp_add]
  ring

end ThisWork
