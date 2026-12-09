module

public import ThisWork.AnchorTransfer
public import ThisWork.OffCutGlobalData

/-! Quantitative kernel growth at moving saddles, with the common Gamma
normalization and the limiting saddle value kept explicit. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric
open scoped Topology OnePoint

theorem exists_local_signedPhase_lipschitz (chart : ℤ) (r : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ) (j : ℤ)
    {ζ : ℂ} (hζ : (chart : ℂ) * ζ ∈ Complex.slitPlane) :
    ∃ d > 0, ∃ L ≥ 0, ∀ s ∈ ball ζ d,
      ‖signedPhase chart r A z j s - signedPhase chart r A z j ζ‖ ≤ ‖s - ζ‖ * L := by
  let U : Set ℂ := {s | (chart : ℂ) * s ∈ Complex.slitPlane}
  have hU : IsOpen U := Complex.isOpen_slitPlane.preimage (by fun_prop)
  obtain ⟨d, hd, _, _, _, _, _, _, hclosed, _⟩ :=
    exists_local_slit_region hζ hU hζ
  have hEq : DifferentiableOn ℂ (signedLimit chart r A z j) U :=
    fun _ hs => (hasDerivAt_signedLimit chart r A z j hs).differentiableAt.differentiableWithinAt
  obtain ⟨L, hL⟩ := (isCompact_closedBall ζ d).exists_bound_of_continuousOn (hEq.continuousOn.mono hclosed)
  refine ⟨d, hd, max 0 L, le_max_left _ _, fun s hs => ?_⟩
  have h := Analytic.norm_primitive_sub_le_ball (q := fun _ : ℂ => (0 : ℂ))
    (mem_ball_self hd) hs
    (fun t ht => hasDerivAt_signedPhase chart r A z j (hclosed (ball_subset_closedBall ht)))
    (fun t _ => hasDerivAt_const t (0 : ℂ))
    (by simpa only [sub_zero] using (hEq.continuousOn.mono
      (fun _ ht => hclosed (ball_subset_closedBall ht))))
    (fun t ht => by simpa only [sub_zero] using
      (hL t (ball_subset_closedBall ht)).trans (le_max_right 0 L))
  simpa only [sub_self, sub_zero] using h

theorem exists_local_limitingPhase_lipschitz (r : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ) (j : ℤ)
    {ζ : ℂ} (hζ : ζ ∈ Complex.slitPlane) :
    ∃ d > 0, ∃ L ≥ 0, ∀ s ∈ ball ζ d,
      ‖signedPhase 1 r A z j s - signedPhase 1 r A z j ζ‖ ≤ ‖s - ζ‖ * L := by
  exact exists_local_signedPhase_lipschitz 1 r A z j (by simpa using hζ)

theorem uniform_log_norm_kernel_near_saddle {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z a auxB : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z) (ha : 0 < a)
    (b : ℕ) (j : ℤ) (E : ℝ) :
    ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ σ : ℂ, ‖σ - parabolicPoint a auxB‖ ≤ E * smallParameter r n →
      |Real.log ‖kernel r b A z j n ((largeScale r n : ℂ) * σ)‖ - Real.log (commonScale r b A z n) -
        largeScale r n * (signedPhase 1 r A z j (parabolicPoint a auxB)).re| ≤
          C * (largeScale r n * smallParameter r n) := by
  obtain ⟨Ca, hCa, hanchor⟩ := uniform_log_norm_kernel_parabola hr hA hz b j ha (abs_nonneg auxB)
  obtain ⟨d, hd, L, hL, hphase⟩ := exists_local_limitingPhase_lipschitz r A z j (parabolicPoint_mem_slitPlane ha auxB)
  have ht : Tendsto (fun n => E * smallParameter r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (smallParameter_tendsto (show 0 < r by omega)).const_mul E
  refine ⟨Ca + L * |E|, by positivity, ?_⟩
  filter_upwards [hanchor, ht.eventually_lt_const (lt_min hd (by positivity : 0 < a ^ 2 / 8)),
    eventually_gt_atTop (0 : ℕ)] with n hn hsmall hn0 σ hσ
  have hδ : ‖σ - parabolicPoint a auxB‖ ≤ a ^ 2 / 8 := hσ.trans
    (le_of_lt (hsmall.trans_le (min_le_right _ _)))
  have hs : σ ∈ ball (parabolicPoint a auxB) d := by
    rw [mem_ball, dist_eq_norm]
    exact hσ.trans_lt (hsmall.trans_le (min_le_left _ _))
  have he := hn (σ - parabolicPoint a auxB) hδ auxB le_rfl
  rw [sub_add_cancel] at he
  have hp := (Complex.abs_re_le_norm (signedPhase 1 r A z j σ -
    signedPhase 1 r A z j (parabolicPoint a auxB))).trans
      ((hphase σ hs).trans (mul_le_mul_of_nonneg_right hσ hL))
  rw [Complex.sub_re] at hp
  have hR : 0 ≤ largeScale r n := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn0) _).le
  have hε : 0 ≤ smallParameter r n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hE := mul_le_mul_of_nonneg_right (le_abs_self E) hε
  have hdiff := mul_le_mul_of_nonneg_left hp hR
  exact abs_le.mpr ⟨by nlinarith [(abs_le.mp he).1, (abs_le.mp hp).1,
    mul_le_mul_of_nonneg_left hE (mul_nonneg hR hL)],
    by nlinarith [(abs_le.mp he).2, (abs_le.mp hp).2,
      mul_le_mul_of_nonneg_left hE (mul_nonneg hR hL)]⟩

namespace OffCutLocalData

theorem saddleKernel_growth {r : ℕ} (hr : 3 ≤ r) {A : Fin (r - 1) → ℝ} {z θ : ℝ} {j : ℤ}
    (D : OffCutLocalData r A z j θ) (hA : ∀ i, 0 < A i) (hz : 0 < z) (b : ℕ) :
    ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      |Real.log ‖D.saddleKernel b n‖ - Real.log (commonScale r b A z (D.localData.index n)) -
        (-(r : ℝ) * (parabolicPoint D.a D.b).re) * largeScale r (D.localData.index n)| ≤
          C * (largeScale r (D.localData.index n) * smallParameter r (D.localData.index n)) := by
  obtain ⟨C, hC, hb⟩ := uniform_log_norm_kernel_near_saddle (auxB := D.b) hr hA hz D.a_pos b j D.family.errorConstant
  have hzero : signedLimit 1 r A z j (parabolicPoint D.a D.b) = 0 := by
    simpa only [parameterEquation, Analytic.sequenceFamily_infty, D.family.saddle_limit]
      using D.family.equation_zero ∞
  have hp : (signedPhase 1 r A z j (parabolicPoint D.a D.b)).re =
      -(r : ℝ) * (parabolicPoint D.a D.b).re := by
    simp only [signedPhase, hzero, zero_sub, mul_neg, Complex.neg_re,
      Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
    ring
  refine ⟨C, hC, ?_⟩
  filter_upwards [D.localData.index_tendsto.eventually hb] with n hn
  have he := hn (D.localData.center n) (D.family.displacement (n + D.localData.shift))
  rw [hp] at he
  change |Real.log ‖kernel r b A z j (D.localData.index n)
    ((largeScale r (D.localData.index n) : ℂ) * D.localData.center n)‖ - _ - _| ≤ _
  convert he using 1; ring_nf

end OffCutLocalData
end ThisWork
