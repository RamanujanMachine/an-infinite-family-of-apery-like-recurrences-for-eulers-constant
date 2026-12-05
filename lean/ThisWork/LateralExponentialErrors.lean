module

public import ThisWork.LateralRealAsymptotics

/-! Subleading exponential costs are absorbed by the fixed global saddle
gap after applying the Gaussian normalizer. -/

@[expose] public section
namespace ThisWork.LateralLocalData

open Set Filter Metric MeasureTheory
open scoped Topology

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

theorem realNormalizer_absorbs_subleading (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b : ℕ) {g : ℝ} (hg : 0 < g) (E : ℕ → ℝ)
    (hE : Tendsto (fun n => E n / largeScale r (D.localData.index n)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖D.realNormalizer b n‖ * (1 + largeScale r (D.localData.index n)) *
      commonScale r b A z (D.localData.index n) *
        Real.exp ((((r : ℝ) * saddleScale r A z) - g) * largeScale r (D.localData.index n) + E n))
      atTop (𝓝 0) := by
  obtain ⟨B, hB, hnorm⟩ := D.realNormalizer_kernel_bound (by omega) hA b
  obtain ⟨C, _, hkernel⟩ := D.saddleKernel_growth hr hA hz b
  have hRlim := (largeScale_tendsto (by omega : 1 < r)).comp D.localData.index_tendsto
  have hsmall : ∀ᶠ n : ℕ in atTop, C * smallParameter r (D.localData.index n) < g / 4 := by
    have ht := ((smallParameter_tendsto (by omega : 0 < r)).comp D.localData.index_tendsto).const_mul C
    exact ht.eventually_lt_const (by simpa only [mul_zero] using (show 0 < g / 4 by positivity))
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖D.realNormalizer b n‖ * (1 + largeScale r (D.localData.index n)) * commonScale r b A z (D.localData.index n) *
        Real.exp ((((r : ℝ) * saddleScale r A z) - g) * largeScale r (D.localData.index n) + E n) ≤
      (2 * B) * (largeScale r (D.localData.index n) * Real.exp (-(g / 2) * largeScale r (D.localData.index n))) := by
    filter_upwards [hnorm, hkernel, hsmall, hE.eventually_lt_const (show 0 < g / 4 by positivity),
      hRlim.eventually (eventually_ge_atTop (1 : ℝ))] with n hn hk hs he hRn
    let R := largeScale r (D.localData.index n)
    have hR1 : 1 ≤ R := hRn
    have hR : 0 < R := zero_lt_one.trans_le hR1
    have hK : 0 < ‖D.saddleKernel b n‖ := norm_pos_iff.mpr (D.saddleKernel_ne_zero hA b n)
    have hscale : 0 < commonScale r b A z (D.localData.index n) := commonScale_pos hA hz b (D.localData.index n)
    have hErr : E n ≤ (g / 4) * R := (div_le_iff₀ hR).mp he.le
    change |Real.log ‖D.saddleKernel b n‖ - Real.log (commonScale r b A z (D.localData.index n)) -
      R * ((r : ℝ) * saddleScale r A z)| ≤ C * (R * smallParameter r (D.localData.index n)) at hk
    have hmain : commonScale r b A z (D.localData.index n) *
        Real.exp ((((r : ℝ) * saddleScale r A z) - g) * R + E n) ≤
          ‖D.saddleKernel b n‖ * Real.exp (-(g / 2) * R) :=
      exp_gap_of_log_error hK hscale hk
        (by nlinarith [mul_le_mul_of_nonneg_right hs.le hR.le])
    calc
      _ = (‖D.realNormalizer b n‖ * (1 + R)) * (commonScale r b A z (D.localData.index n) *
          Real.exp ((((r : ℝ) * saddleScale r A z) - g) * R + E n)) := by ring
      _ ≤ (‖D.realNormalizer b n‖ * (1 + R)) * (‖D.saddleKernel b n‖ * Real.exp (-(g / 2) * R)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = (‖D.realNormalizer b n‖ * ‖D.saddleKernel b n‖) * (1 + R) * Real.exp (-(g / 2) * R) := by ring
      _ ≤ B * (1 + R) * Real.exp (-(g / 2) * R) := by gcongr
      _ ≤ B * (2 * R) * Real.exp (-(g / 2) * R) := by gcongr; linarith
      _ = _ := by ring
  have hdecay : Tendsto (fun n => (2 * B) *
      (largeScale r (D.localData.index n) * Real.exp (-(g / 2) * largeScale r (D.localData.index n)))) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, mul_zero, Function.comp_def] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (g / 2) (half_pos hg)).comp hRlim).const_mul (2 * B)
  apply squeeze_zero' (Eventually.of_forall (fun n => ?_)) hbound hdecay
  have hR : 0 ≤ largeScale r (D.localData.index n) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hs := (commonScale_pos hA hz b (D.localData.index n)).le
  positivity

theorem outsideRealMomentNorm_nonneg (b k n : ℕ) : 0 ≤ D.outsideRealMomentNorm b k n := by
  classical
  dsimp only [outsideRealMomentNorm]
  apply integral_nonneg
  intro x
  dsimp only [Set.indicator]
  split_ifs
  · exact norm_nonneg _
  · exact le_rfl

theorem normalized_outside_real_mass_vanish (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) (E : ℕ → ℝ)
    (hE : Tendsto (fun n => E n / largeScale r (D.localData.index n)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖D.realNormalizer b n‖ * Real.exp (E n) * D.outsideRealMomentNorm b k n)
      atTop (𝓝 0) := by
  obtain ⟨g, hg, C, hC, hb⟩ := D.real_moment_remainder_with_abs hr hA hz b k
  have ht := D.realNormalizer_absorbs_subleading hr hA hz b hg E hE
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖D.realNormalizer b n‖ * Real.exp (E n) * D.outsideRealMomentNorm b k n ≤
      C * (‖D.realNormalizer b n‖ * (1 + largeScale r (D.localData.index n)) *
        commonScale r b A z (D.localData.index n) *
        Real.exp ((((r : ℝ) * saddleScale r A z) - g) * largeScale r (D.localData.index n) + E n)) := by
    filter_upwards [hb] with n hn
    calc
      _ ≤ (‖D.realNormalizer b n‖ * Real.exp (E n)) *
          (C * (1 + largeScale r (D.localData.index n)) * commonScale r b A z (D.localData.index n) *
            Real.exp ((((r : ℝ) * saddleScale r A z) - g) * largeScale r (D.localData.index n))) :=
        mul_le_mul_of_nonneg_left hn.2.2 (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  apply squeeze_zero' (Eventually.of_forall (fun n => mul_nonneg (by positivity)
    (D.outsideRealMomentNorm_nonneg b k n))) hbound
  simpa only [mul_zero] using ht.const_mul C

end ThisWork.LateralLocalData
