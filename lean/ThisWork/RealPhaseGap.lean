module

public import ThisWork.LateralStirling
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Global phase separation from the negative-real saddle, including the
endpoint where the scaled variable tends to zero. -/

@[expose] public section
namespace ThisWork

open Set Metric

/-- This form is continuous at zero. -/
theorem realSaddlePhase_eq {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    realSaddlePhase c t = t * (1 + Real.log c) - t * Real.log t := by
  by_cases ht : t = 0
  · simp [realSaddlePhase, ht]
  · rw [realSaddlePhase, Real.log_div hc ht]
    ring

theorem continuous_realSaddlePhase {c : ℝ} (hc : c ≠ 0) : Continuous (realSaddlePhase c) := by
  have he : realSaddlePhase c = fun t => t * (1 + Real.log c) - t * Real.log t :=
    funext (realSaddlePhase_eq hc)
  rw [he]
  exact (continuous_id.mul_const _).sub Real.continuous_mul_log

theorem realSaddlePhase_gap {c T h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    ∃ g > 0, ∀ t : ℝ, 0 ≤ t → t ≤ T → h ≤ |t - c| → realSaddlePhase c t ≤ c - g := by
  let K : Set ℝ := Icc 0 T ∩ {t | h ≤ |t - c|}
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs))
  have hstrict (t : ℝ) (ht : t ∈ K) : realSaddlePhase c t < c := by
    have hne : t ≠ c := by intro he; have h := ht.2; simp [he] at h; linarith
    rcases eq_or_lt_of_le ht.1.1 with he | hp
    · simp [← he, realSaddlePhase]; exact hc
    · exact realSaddlePhase_strict_max hc hp hne
  by_cases hne : K.Nonempty
  · obtain ⟨t, ht, hmax⟩ := hK.exists_isMaxOn hne (continuous_realSaddlePhase hc.ne').continuousOn
    refine ⟨(c - realSaddlePhase c t) / 2, by linarith [hstrict t ht], ?_⟩
    intro u hu huT huh
    have hm : realSaddlePhase c u ≤ realSaddlePhase c t := hmax ⟨⟨hu, huT⟩, huh⟩
    linarith [hstrict t ht]
  · refine ⟨c / 2, half_pos hc, fun t ht htT hth => ?_⟩
    exact (hne ⟨t, ⟨⟨ht, htT⟩, hth⟩⟩).elim

end ThisWork
