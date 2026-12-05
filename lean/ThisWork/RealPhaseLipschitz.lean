module

public import ThisWork.RealPhaseGap

/-! A fixed compact derivative bound controls displacement of the exact
real saddle at the scale required by the logarithmic growth estimate. -/

@[expose] public section
namespace ThisWork

open Set Metric

theorem hasDerivAt_realSaddlePhase {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (realSaddlePhase c) (Real.log c - Real.log t) t := by
  have he : realSaddlePhase c = fun u => u * (1 + Real.log c) - u * Real.log u :=
    funext (realSaddlePhase_eq hc.ne')
  rw [he]
  convert ((hasDerivAt_id t).mul_const (1 + Real.log c)).sub (Real.hasDerivAt_mul_log ht.ne') using 1
  · funext u
    dsimp only [Pi.sub_apply, id_eq]
  · ring

theorem realSaddlePhase_local_lipschitz {c : ℝ} (hc : 0 < c) :
    ∃ L ≥ 0, ∀ t ∈ Icc (c / 2) (3 * c / 2),
      |realSaddlePhase c t - c| ≤ L * |t - c| := by
  have hdcont : ContinuousOn (fun t => Real.log c - Real.log t) (Icc (c / 2) (3 * c / 2)) :=
    continuous_const.continuousOn.sub (Real.continuousOn_log.mono (fun t ht =>
      show t ∈ ({0} : Set ℝ)ᶜ from ne_of_gt (by linarith [ht.1])))
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hdcont
  refine ⟨max 0 L, le_max_left _ _, fun t ht => ?_⟩
  have h := (convex_Icc (c / 2) (3 * c / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hasDerivAt_realSaddlePhase hc (by linarith [hu.1])).hasDerivWithinAt)
    (fun u hu => (hL u hu).trans (le_max_right 0 L)) ht (show c ∈ Icc (c / 2) (3 * c / 2) by constructor <;> linarith)
  simpa only [realSaddlePhase_self hc, Real.norm_eq_abs,
    abs_sub_comm c (realSaddlePhase c t), abs_sub_comm c t] using h

end ThisWork
