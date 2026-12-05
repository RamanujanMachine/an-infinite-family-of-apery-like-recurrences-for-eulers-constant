module

public import ThisWork.Scales

/-! A contour displacement tending to infinity in the original variable,
but tending to zero on the Gaussian scale. -/

@[expose] public section
namespace ThisWork

open Filter
open scoped Topology

noncomputable def mesoscopicHeight (r n : ℕ) : ℝ :=
  largeScale r n ^ (1 / 4 : ℝ)

theorem mesoscopicHeight_tendsto {r : ℕ} (hr : 1 < r) :
    Tendsto (mesoscopicHeight r) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp (largeScale_tendsto hr)

theorem mesoscopicHeight_quadratic_cost {r : ℕ} (hr : 1 < r) :
    Tendsto (fun n => mesoscopicHeight r n ^ 2 / largeScale r n) atTop (𝓝 0) := by
  apply (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (largeScale_tendsto hr))).congr'
  filter_upwards [(largeScale_tendsto hr).eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  dsimp only [mesoscopicHeight]
  rw [← Real.rpow_mul_natCast hn.le]
  norm_num
  rw [show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub_one hn.ne']

theorem mesoscopicHeight_scaled_ratio {r : ℕ} (hr : 1 < r) :
    Tendsto (fun n => mesoscopicHeight r n / largeScale r n) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun n => by dsimp only [mesoscopicHeight, largeScale]; positivity))
    ?_ (mesoscopicHeight_quadratic_cost hr)
  filter_upwards [(mesoscopicHeight_tendsto hr).eventually (eventually_ge_atTop (1 : ℝ))] with n hn
  exact div_le_div_of_nonneg_right (by nlinarith) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem mesoscopicHeight_vertical_cost {r : ℕ} (hr : 1 < r) :
    Tendsto (fun n => (|mesoscopicHeight r n| ^ 2 + 2 * |mesoscopicHeight r n|) /
      largeScale r n) atTop (𝓝 0) := by
  have ht := (mesoscopicHeight_quadratic_cost hr).add
    ((mesoscopicHeight_scaled_ratio hr).const_mul 2)
  simp only [mul_zero, add_zero] at ht
  convert ht using 1
  ext n
  rw [abs_of_nonneg (show 0 ≤ mesoscopicHeight r n from Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) _)]
  ring

theorem mesoscopic_periodic_error {r : ℕ} (hr : 1 < r) :
    Tendsto (fun n => Real.exp (-2 * Real.pi * mesoscopicHeight r n)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_neg (by nlinarith [Real.pi_pos] : -2 * Real.pi < 0)).mpr
      (mesoscopicHeight_tendsto hr))

end ThisWork
