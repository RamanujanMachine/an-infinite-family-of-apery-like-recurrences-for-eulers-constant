module

public import ThisWork.LateralWindowBounds
public import ThisWork.RealPhaseGap

/-! A fixed distance from the limiting saddle gives an exponential gap in
the regular kernel, uniformly down to unscaled distance two from the origin. -/

@[expose] public section
namespace ThisWork

open Set Filter
open scoped Topology

theorem uniform_lateralKernel_phase_gap {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z T h : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (hT : 0 < T) (hh : 0 < h) (b : ℕ) :
    ∃ g > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      0 < t → t ≤ T → 2 ≤ largeScale r n * t → h ≤ |t - saddleScale r A z| →
      ‖signedKernel (-1) r b A z 0 n (-(largeScale r n : ℂ) * (t : ℂ))‖ ≤
        commonScale r b A z n *
          Real.exp ((((r : ℝ) * saddleScale r A z) - g) * largeScale r n) := by
  obtain ⟨g, hg, hgap⟩ := realSaddlePhase_gap (T := T) (saddleScale_pos hA hz) hh
  obtain ⟨C, _, hb⟩ := uniform_log_norm_lateralKernel_real_window hr hA hz hT b
  have hsmall : ∀ᶠ n : ℕ in atTop, C * smallParameter r n < (r : ℝ) * g / 2 := by
    have ht : Tendsto (fun n => C * smallParameter r n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (smallParameter_tendsto (by omega : 0 < r)).const_mul C
    exact ht.eventually_lt_const (by positivity)
  refine ⟨(r : ℝ) * g / 2, by positivity, ?_⟩
  filter_upwards [hb, hsmall] with n hn hCn t ht htT hRt hdist
  have hpoint := (abs_le.mp (hn t ht htT hRt)).2
  have hR : 0 ≤ largeScale r n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hphase := mul_le_mul_of_nonneg_left (hgap t ht.le htT hdist)
    (mul_nonneg (Nat.cast_nonneg r) hR)
  calc
    _ ≤ Real.exp (Real.log ‖signedKernel (-1) r b A z 0 n (-(largeScale r n : ℂ) * (t : ℂ))‖) := Real.le_exp_log _
    _ ≤ Real.exp (Real.log (commonScale r b A z n) +
        (((r : ℝ) * saddleScale r A z) - (r : ℝ) * g / 2) * largeScale r n) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hCn.le hR])
    _ = _ := by rw [Real.exp_add, Real.exp_log (commonScale_pos hA hz b n)]

end ThisWork
