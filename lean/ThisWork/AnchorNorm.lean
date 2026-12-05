module

public import ThisWork.SignedKernelNorm
public import ThisWork.KernelApproximation
public import ThisWork.HankelTails

/-! Absolute normalization at a positive real anchor. Off-cut saddles can
then be reached by integrating the exact logarithmic derivative. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric
open scoped Topology

theorem uniform_log_norm_kernel_positive_anchor {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z q : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z) (hq : 0 < q)
    (b : ℕ) (j : ℤ) :
    ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      |Real.log ‖kernel r b A z j n ((largeScale r n : ℂ) * (q : ℂ))‖ -
        Real.log (commonScale r b A z n) - largeScale r n * (signedPhase 1 r A z j q).re| ≤
          C * (largeScale r n * smallParameter r n) := by
  obtain ⟨G, hG, hg⟩ := Analytic.uniform_scaled_gammaNormError_right hq hq
  have hu (i : Fin (r - 1)) := uniform_rightGammaNormError (show 1 ≤ r by omega) (hA i) hq
  choose C hC hb using hu
  refine ⟨(r : ℝ) * G * ((r : ℝ) + 1) + ∑ i, C i,
    add_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => hC i)), ?_⟩
  filter_upwards [(largeScale_tendsto (show 1 < r by omega)).eventually hg,
    Filter.eventually_all.mpr hb, eventually_scaled_slit_in_kernelDomain (by omega : 0 < r) hA q,
    eventually_ge_atTop (1 : ℕ)] with n hnG hnC hdom hn1
  have hqnorm : ‖(q : ℂ)‖ ≤ q := by rw [Complex.norm_of_nonneg hq.le]
  have hGamma : |Analytic.gammaNormError ((largeScale r n : ℂ) * (q : ℂ))| ≤
      (G * ((r : ℝ) + 1)) * (largeScale r n * smallParameter r n) := by
    calc
      _ ≤ G * (1 + Real.log (largeScale r n)) := hnG.2 q hqnorm (by simp)
      _ ≤ G * (((r : ℝ) + 1) * (largeScale r n * smallParameter r n)) :=
        mul_le_mul_of_nonneg_left (one_add_log_largeScale_le hr hn1) hG
      _ = _ := by ring
  have hupper : (∑ i, |rightGammaNormError r (A i) n q|) ≤
      (∑ i, C i) * (largeScale r n * smallParameter r n) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => hnC i q hqnorm)
  have hx : (largeScale r n : ℂ) * (q : ℂ) ∈ kernelDomain r A n :=
    hdom q (by simp) (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hq)))
  have herr : Real.log ‖kernel r b A z j n ((largeScale r n : ℂ) * (q : ℂ))‖ -
      Real.log (commonScale r b A z n) - largeScale r n * (signedPhase 1 r A z j q).re =
      (r : ℝ) * Analytic.gammaNormError ((largeScale r n : ℂ) * (q : ℂ)) +
        ∑ i, rightGammaNormError r (A i) n q := by
    rw [kernel_eq_signedKernel]
    simpa only [Int.cast_one, one_mul, mul_one, sub_self, zero_div, mul_zero, zero_mul, sub_zero] using
      log_norm_signedKernel_error (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1)
        (by omega : 0 < r) hA b z hz j (by omega : 0 < n)
        (by simpa using (Complex.mem_slitPlane_iff.mpr (Or.inl hq) : (q : ℂ) ∈ Complex.slitPlane))
        ⟨by simpa using hx.1, upper_re_pos hx⟩

  rw [herr]
  have hmain := mul_le_mul_of_nonneg_left hGamma (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  have hsum := Finset.abs_sum_le_sum_abs (s := Finset.univ) (f := fun i => rightGammaNormError r (A i) n q)
  have hadd := abs_add_le ((r : ℝ) * Analytic.gammaNormError ((largeScale r n : ℂ) * (q : ℂ)))
    (∑ i, rightGammaNormError r (A i) n q)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r)] at hadd
  nlinarith


end ThisWork
