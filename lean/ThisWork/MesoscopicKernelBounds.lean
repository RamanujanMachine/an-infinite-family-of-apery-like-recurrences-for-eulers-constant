module

public import ThisWork.MesoscopicScale
public import ThisWork.LateralVerticalBounds

/-! Uniform control of the mesoscopic displacement on negative saddle
windows. The error tends to zero even before integrating. -/

@[expose] public section
namespace ThisWork

open Set Filter
open scoped Topology

theorem mesoscopic_lateral_vertical_bound {r : ℕ} (hr : 1 < r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (b : ℕ) (z : ℝ)
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, u ≤ -κ * largeScale r n → |v| ≤ mesoscopicHeight r n →
      |Real.log ‖signedKernel (-1) r b A z 0 n ((u : ℂ) + (v : ℂ) * Complex.I)‖ -
        Real.log ‖signedKernel (-1) r b A z 0 n u‖| ≤
      ((2 * (r : ℝ) - 1) / κ) *
        ((|mesoscopicHeight r n| ^ 2 + 2 * |mesoscopicHeight r n|) / largeScale r n) := by
  filter_upwards [(largeScale_tendsto hr).eventually (eventually_ge_atTop (1 / κ)),
    (largeScale_tendsto hr).eventually (eventually_gt_atTop (0 : ℝ))] with n hn hR u v hu hv
  have hκR : 1 ≤ κ * largeScale r n := by nlinarith [(div_le_iff₀ hκ).mp hn]
  have hu1 : u ≤ -1 := by linarith
  have hH : 0 ≤ mesoscopicHeight r n := Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) _
  have hv' : |v| ≤ |mesoscopicHeight r n| := hv.trans (le_abs_self _)
  have hnum : |v| ^ 2 + 2 * |v| ≤ |mesoscopicHeight r n| ^ 2 + 2 * |mesoscopicHeight r n| := by
    nlinarith [abs_nonneg v, abs_nonneg (mesoscopicHeight r n)]
  have hC : 0 ≤ 2 * (r : ℝ) - 1 := by
    have h : (1 : ℝ) < r := by exact_mod_cast hr
    linarith
  calc
    _ ≤ (2 * (r : ℝ) - 1) * ((|v| ^ 2 + 2 * |v|) / (1 - u)) :=
      log_norm_lateralKernel_vertical (by omega) hA b z n hu1
    _ ≤ (2 * (r : ℝ) - 1) *
        ((|mesoscopicHeight r n| ^ 2 + 2 * |mesoscopicHeight r n|) / (κ * largeScale r n)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply (div_le_div_of_nonneg_right hnum (by linarith : 0 ≤ 1 - u)).trans
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hκ hR) (by linarith)
    _ = _ := by field_simp

end ThisWork
