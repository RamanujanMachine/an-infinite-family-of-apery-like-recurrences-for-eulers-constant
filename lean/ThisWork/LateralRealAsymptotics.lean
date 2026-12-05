module

public import ThisWork.LateralRealRemainder
public import ThisWork.LateralSaddleGrowth
public import ThisWork.LateralWindowAsymptotics
public import ThisWork.GrowthRates

/-! Full real-contour asymptotics of the regular model, obtained by adding
its exponentially small remainder to the shared Neuschel window. -/

@[expose] public section
namespace ThisWork.LateralLocalData

open Set Filter Metric
open scoped Topology

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

theorem real_moment_relative_remainder (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z) (b k : ℕ) :
    ∃ g > 0, ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      ‖(lateralRealMoment r b A z (D.localData.index n) k -
          (largeScale r (D.localData.index n) : ℂ) * D.realWindowMoment b k n) /
        ((largeScale r (D.localData.index n) : ℂ) * D.saddleKernel b n)‖ ≤
          C * Real.exp (-g * largeScale r (D.localData.index n)) := by
  obtain ⟨g, hg, C, hC, hb⟩ := D.real_moment_remainder hr hA hz b k
  obtain ⟨E, _, hkernel⟩ := D.saddleKernel_growth hr hA hz b
  have hsmall : ∀ᶠ n : ℕ in atTop, E * smallParameter r (D.localData.index n) < g / 2 := by
    have ht := ((smallParameter_tendsto (by omega : 0 < r)).comp D.localData.index_tendsto).const_mul E
    exact ht.eventually_lt_const (by simpa only [mul_zero] using half_pos hg)
  refine ⟨g / 2, half_pos hg, 2 * C, by positivity, ?_⟩
  filter_upwards [hb, hkernel, hsmall, ((largeScale_tendsto (by omega : 1 < r)).comp D.localData.index_tendsto).eventually
    (eventually_ge_atTop (1 : ℝ))] with n hn hnK hnE hnR
  let R := largeScale r (D.localData.index n)
  have hR1 : 1 ≤ R := hnR
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hK : 0 < ‖D.saddleKernel b n‖ := norm_pos_iff.mpr (D.saddleKernel_ne_zero hA b n)
  have hs : 0 < commonScale r b A z (D.localData.index n) := commonScale_pos hA hz b (D.localData.index n)
  change |Real.log ‖D.saddleKernel b n‖ - Real.log (commonScale r b A z (D.localData.index n)) -
    R * ((r : ℝ) * saddleScale r A z)| ≤ E * (R * smallParameter r (D.localData.index n)) at hnK
  have hscale : commonScale r b A z (D.localData.index n) *
      Real.exp ((((r : ℝ) * saddleScale r A z) - g) * R) ≤
        ‖D.saddleKernel b n‖ * Real.exp (-(g / 2) * R) := by
    simpa only [add_zero] using exp_gap_of_log_error (E := 0) hK hs hnK
      (by nlinarith [mul_le_mul_of_nonneg_right hnE.le hR.le])
  rw [norm_div, norm_mul, Complex.norm_of_nonneg hR.le]
  apply (div_le_iff₀ (mul_pos hR hK)).mpr
  calc
    _ ≤ C * (1 + R) * commonScale r b A z (D.localData.index n) *
        Real.exp ((((r : ℝ) * saddleScale r A z) - g) * R) := hn.2
    _ = (C * (1 + R)) * (commonScale r b A z (D.localData.index n) *
        Real.exp ((((r : ℝ) * saddleScale r A z) - g) * R)) := by ring
    _ ≤ (C * (1 + R)) * (‖D.saddleKernel b n‖ * Real.exp (-(g / 2) * R)) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = (C * ‖D.saddleKernel b n‖ * Real.exp (-(g / 2) * R)) * (1 + R) := by ring
    _ ≤ (C * ‖D.saddleKernel b n‖ * Real.exp (-(g / 2) * R)) * (2 * R) :=
      mul_le_mul_of_nonneg_left (by linarith : 1 + R ≤ 2 * R) (by positivity)
    _ = _ := by ring

noncomputable def realNormalizer (b n : ℕ) : ℂ :=
  D.localData.normalizer 1 (D.saddleKernel b) n

/-- Full real-contour moment extraction, with no assumed scalar asymptotic. -/
theorem real_normalized_moment_tendsto (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z) (b k : ℕ) :
    Tendsto (fun n => D.realNormalizer b n * lateralRealMoment r b A z (D.localData.index n) k)
      atTop (𝓝 ((-(saddleScale r A z : ℂ)) ^ k)) := by
  obtain ⟨g, hg, C, _, hb⟩ := D.real_moment_relative_remainder hr hA hz b k
  have ht := D.localData.normalized_modelMoment_tendsto (by omega) one_ne_zero k
    (Eventually.of_forall (D.saddleKernel_ne_zero hA b)) (D.realWindowMoment_eq_phase (by omega) hA b k)
    hg (C := C) (P := fun n => lateralRealMoment r b A z (D.localData.index n) k / (largeScale r (D.localData.index n) : ℂ)) ?_
  · apply ht.congr'
    exact Eventually.of_forall (fun n => by dsimp only [realNormalizer, CompactSaddleFamily.LocalParabolicData.normalizer]; ring)
  · filter_upwards [hb, ((largeScale_tendsto (by omega : 1 < r)).comp D.localData.index_tendsto).eventually
        (eventually_gt_atTop (0 : ℝ))] with n hn hR
    have hK := D.saddleKernel_ne_zero hA b n
    have he : (lateralRealMoment r b A z (D.localData.index n) k / (largeScale r (D.localData.index n) : ℂ) -
        D.realWindowMoment b k n) / D.saddleKernel b n =
        (lateralRealMoment r b A z (D.localData.index n) k - (largeScale r (D.localData.index n) : ℂ) * D.realWindowMoment b k n) /
          ((largeScale r (D.localData.index n) : ℂ) * D.saddleKernel b n) := by
      field_simp [hK, Complex.ofReal_ne_zero.mpr (show 0 < largeScale r (D.localData.index n) from hR).ne']
    change ‖(lateralRealMoment r b A z (D.localData.index n) k / (largeScale r (D.localData.index n) : ℂ) -
        D.realWindowMoment b k n) / D.saddleKernel b n‖ ≤ _
    rw [he]
    exact hn

theorem realNormalizer_kernel_bound (hr : 1 < r) (hA : ∀ i, 0 < A i) (b : ℕ) :
    ∃ B > 0, ∀ᶠ n : ℕ in atTop, ‖D.realNormalizer b n‖ * ‖D.saddleKernel b n‖ ≤ B := by
  obtain ⟨B, hB, _, _, hb⟩ := D.localData.normalizer_polynomial_bounds hr one_ne_zero one_ne_zero
    (Eventually.of_forall (D.saddleKernel_ne_zero hA b))
  exact ⟨B, hB, hb.mono (fun _ hn => hn.1)⟩

end ThisWork.LateralLocalData
