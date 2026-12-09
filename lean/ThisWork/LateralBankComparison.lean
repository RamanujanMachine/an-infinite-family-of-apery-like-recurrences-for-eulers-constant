module

public import ThisWork.LateralVerticalBounds
public import ThisWork.ShiftedMomentBounds

/-! A coarse left-bank moment bound for closing the distant connector. -/

@[expose] public section
namespace ThisWork

open Set Filter
open scoped Topology

theorem norm_lateralKernel_vertical_le {r : ℕ} (hr : 0 < r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (b : ℕ) (z : ℝ) (n : ℕ)
    {u v : ℝ} (hu : u ≤ -1) :
    ‖signedKernel (-1) r b A z 0 n ((u : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      ‖signedKernel (-1) r b A z 0 n u‖ * Real.exp
        ((2 * (r : ℝ) - 1) * ((|v| ^ 2 + 2 * |v|) / (1 - u))) := by
  apply (norm_lateralKernel_vertical_product hA b n z (by linarith : u < 1)).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hd : 1 ≤ 1 - u := by linarith
  have hp : 0 < 1 - u := by linarith
  have hpow : 1 / (1 - u)^2 ≤ 1 / (1 - u) :=
    one_div_le_one_div_of_le hp (by nlinarith)
  have hsq : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
  have h₁ : (r : ℝ) * (v ^ 2 / 2 * (1 / (1 - u) ^ 2 + 1 / (1 - u))) ≤
      (r : ℝ) * (|v| ^ 2 / (1 - u)) := by
    rw [hsq]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [div_eq_mul_one_div (|v| ^ 2) (1 - u)]
    nlinarith [mul_le_mul_of_nonneg_left hpow (sq_nonneg |v|)]
  refine h₁.trans ?_
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  exact mul_le_mul (by linarith) (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp.le)
    (by positivity) (by linarith)

theorem norm_lateralKernel_bank_le {r : ℕ} (hr : 0 < r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (b : ℕ) (z : ℝ) (n : ℕ)
    {u v H : ℝ} (hu : u ≤ -1) (hv : |v| ≤ H) :
    ‖signedKernel (-1) r b A z 0 n ((u : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      ‖signedKernel (-1) r b A z 0 n u‖ * Real.exp ((2 * (r : ℝ) - 1) * (H ^ 2 + 2 * H)) := by
  have hH : 0 ≤ H := (abs_nonneg v).trans hv
  have hnum : |v| ^ 2 + 2 * |v| ≤ H ^ 2 + 2 * H := by nlinarith [abs_nonneg v]
  have hC : 0 ≤ 2 * (r : ℝ) - 1 := by
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  apply (norm_lateralKernel_vertical_le hr hA b z n hu).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hC
  exact (div_le_self (by positivity) (by linarith : 1 ≤ 1 - u)).trans hnum

theorem norm_lateral_bank_power_le {r : ℕ} (hr : 0 < r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (b : ℕ) (z : ℝ) (n k : ℕ)
    {R u v H : ℝ} (hR : 0 < R) (hu : u ≤ -1) (hv : |v| ≤ H) (hvR : |v| ≤ R) :
    ‖(((u : ℂ) + (v : ℂ) * Complex.I) / (R : ℂ)) ^ k *
      signedKernel (-1) r b A z 0 n ((u : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      (2 : ℝ) ^ k * Real.exp ((2 * (r : ℝ) - 1) * (H ^ 2 + 2 * H)) *
        (‖signedKernel (-1) r b A z 0 n u‖ +
          ‖((u : ℂ) / (R : ℂ)) ^ k * signedKernel (-1) r b A z 0 n u‖) := by
  rw [norm_mul, norm_pow]
  apply (mul_le_mul (Analytic.norm_shifted_scaled_pow_le (u := u) hR hvR k)
    (norm_lateralKernel_bank_le hr hA b z n hu hv) (norm_nonneg _) (by positivity)).trans_eq
  rw [norm_mul, norm_pow]
  ring

end ThisWork
