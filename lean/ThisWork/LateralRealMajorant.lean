module

public import ThisWork.LateralPhaseSeparation
public import ThisWork.LateralTailBounds
public import ThisWork.CompactKernelBounds
public import ThisWork.ErrorScale

/-! A global real-contour majorant outside any fixed saddle window.
The small unscaled segment and the far tail are both included. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric
open scoped Topology

theorem lateral_real_remainder_majorant {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z h : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (hh : 0 < h) (b k : ℕ) :
    ∃ T ≥ 1, saddleScale r A z + h + 1 ≤ T ∧ ∃ g > 0, ∀ᶠ n : ℕ in atTop,
      (∀ x : ℝ, -(largeScale r n * T) ≤ x → x ≤ 1 / 2 →
        h ≤ |x / largeScale r n + saddleScale r A z| →
        ‖signedKernel (-1) r b A z 0 n x‖ ≤ commonScale r b A z n *
          Real.exp ((((r : ℝ) * saddleScale r A z) - g) * largeScale r n)) ∧
      (∀ t : ℝ, T ≤ t → ‖signedKernel (-1) r b A z 0 n (-(largeScale r n : ℂ) * (t : ℂ))‖ ≤
        ‖signedKernel (-1) r b A z 0 n (-(largeScale r n : ℂ) * (T : ℂ))‖ *
          Real.exp (-((k : ℝ) + 1) * largeScale r n * (t - T))) := by
  let c := saddleScale r A z
  have hc : 0 < c := saddleScale_pos hA hz
  have hrc : 0 < (r : ℝ) * c := mul_pos (Nat.cast_pos.mpr (by omega)) hc
  obtain ⟨T₀, hT₀, htail⟩ := uniform_lateral_real_tail_decay hr hA b z ((k : ℝ) + 1)
  let T := max T₀ (c + h + 1)
  have hT : 1 ≤ T := hT₀.trans (le_max_left _ _)
  obtain ⟨g₀, hg₀, hgap⟩ := uniform_lateralKernel_phase_gap hr hA hz
    (lt_of_lt_of_le zero_lt_one hT) hh b
  let K : Set ℂ := closedBall 0 3 ∩ {s : ℂ | s.re ≤ 1 / 2}
  have hK : IsCompact K := (isCompact_closedBall 0 3).inter_right
    (isClosed_le Complex.continuous_re continuous_const)
  obtain ⟨B, hB, C, hC, hcompact⟩ := uniform_lateralKernel_fixed_compact_bound (by omega : 0 < r)
    hA hz b hK (fun s hs => lt_of_le_of_lt hs.2 (by norm_num))
  let E := B + C * (2 * ((r : ℝ) + 1))
  have hsmall := eventually_exp_errorScale_le (by omega : 0 < r) (half_pos hrc) E 0
  let g := min g₀ (((r : ℝ) * c) / 2)
  have hg : 0 < g := lt_min hg₀ (half_pos hrc)
  refine ⟨T, hT, le_max_right _ _, g, hg, ?_⟩
  filter_upwards [hgap, htail, hcompact, hsmall, eventually_ge_atTop (1 : ℕ),
    (largeScale_tendsto (by omega : 1 < r)).eventually (eventually_ge_atTop (1 : ℝ))]
    with n hnG hnT hnK hnE hn1 hR1
  have hR : 0 < largeScale r n := zero_lt_one.trans_le hR1
  refine ⟨fun x hx hxR hdist => ?_, fun t ht => hnT T (le_max_left _ _) t ht⟩
  by_cases hx2 : x ≤ -2
  · let t := -x / largeScale r n
    have ht : 0 < t := div_pos (by linarith) hR
    have htT : t ≤ T := (div_le_iff₀ hR).mpr (by nlinarith)
    have hRt : 2 ≤ largeScale r n * t := by dsimp only [t]; rw [mul_div_cancel₀ _ hR.ne']; linarith
    have hdt : h ≤ |t - c| := by
      have he : t - c = -(x / largeScale r n + c) := by dsimp only [t]; ring
      rw [he, abs_neg]
      exact hdist
    have hp := hnG t ht htT hRt hdt
    have he : -(largeScale r n : ℂ) * (t : ℂ) = (x : ℂ) := by
      dsimp only [t]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hR.ne']
    rw [he] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith [min_le_left g₀ (((r : ℝ) * c) / 2)] :
        (r : ℝ) * c - g₀ ≤ (r : ℝ) * c - g) hR.le))
      (commonScale_pos hA hz b n).le)
  · have hxK : (x : ℂ) ∈ K := by
      constructor
      · simp only [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact hxR
    have hp := hnK x hxK
    have hpoly := polynomial_le_exp_errorScale hr hn1 hB hC
    have he : Real.exp (E * (largeScale r n * smallParameter r n)) ≤
        Real.exp ((((r : ℝ) * c) - g) * largeScale r n) := by
      have h := hnE
      simp only [zero_mul, sub_zero] at h
      exact h.trans (Real.exp_le_exp.mpr (by
        nlinarith [min_le_right g₀ (((r : ℝ) * c) / 2)]))
    calc
      _ ≤ (B * Real.exp (C * (1 + Real.log (n : ℝ)) )) * commonScale r b A z n := by
        convert hp using 1; ring
      _ ≤ Real.exp (E * (largeScale r n * smallParameter r n)) * commonScale r b A z n :=
        mul_le_mul_of_nonneg_right hpoly (commonScale_pos hA hz b n).le
      _ ≤ _ := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right he (commonScale_pos hA hz b n).le

end ThisWork
