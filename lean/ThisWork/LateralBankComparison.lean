module

public import ThisWork.MesoscopicKernelBounds
public import ThisWork.ShiftedMomentBounds

/-! Absolute bank comparisons: a coarse global bound and a sharp uniform
bound on the negative saddle window. -/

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
  have hb := (abs_le.mp (log_norm_lateralKernel_vertical hr hA b z n (v := v) hu)).2
  have hreal : 0 < ‖signedKernel (-1) r b A z 0 n u‖ := norm_pos_iff.mpr
    (lateralKernel_ne_zero_of_re_lt_one hA b z n (by change u < 1; linarith))
  calc
    _ ≤ Real.exp (Real.log ‖signedKernel (-1) r b A z 0 n ((u : ℂ) + (v : ℂ) * Complex.I)‖) := Real.le_exp_log _
    _ ≤ Real.exp (Real.log ‖signedKernel (-1) r b A z 0 n u‖ +
        (2 * (r : ℝ) - 1) * ((|v| ^ 2 + 2 * |v|) / (1 - u))) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log hreal]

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

theorem eventually_lateralKernel_mesoscopic_near {r : ℕ} (hr : 1 < r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (b : ℕ) (z : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, u ≤ -κ * largeScale r n → |v| ≤ mesoscopicHeight r n →
      ‖signedKernel (-1) r b A z 0 n ((u : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        2 * ‖signedKernel (-1) r b A z 0 n u‖ := by
  have ht := (mesoscopicHeight_vertical_cost hr).const_mul ((2 * (r : ℝ) - 1) / κ)
  have hsmall := ht.eventually_lt_const (by simpa only [mul_zero] using Real.log_pos (by norm_num : (1 : ℝ) < 2))
  filter_upwards [mesoscopic_lateral_vertical_bound hr hA b z hκ, hsmall] with n hn hs u v hu hv
  have h := (abs_le.mp (hn u v hu hv)).2
  have hR : 0 ≤ largeScale r n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hreal : 0 < ‖signedKernel (-1) r b A z 0 n u‖ := norm_pos_iff.mpr
    (lateralKernel_ne_zero_of_re_lt_one hA b z n (by change u < 1; nlinarith))
  calc
    _ ≤ Real.exp (Real.log ‖signedKernel (-1) r b A z 0 n ((u : ℂ) + (v : ℂ) * Complex.I)‖) := Real.le_exp_log _
    _ ≤ Real.exp (Real.log ‖signedKernel (-1) r b A z 0 n u‖ + Real.log 2) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log hreal, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]

end ThisWork
