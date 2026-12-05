module

public import ThisWork.LateralLocalData
public import ThisWork.LateralWindowBounds
public import ThisWork.RealPhaseLipschitz

/-! Quantitative growth at the exact real saddle. The local normalization
is therefore known at the same error scale as the published theorem. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric
open scoped Topology

theorem uniform_lateralKernel_near_real_saddle {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z) (b : ℕ) (E : ℝ) :
    ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      |t - saddleScale r A z| ≤ E * smallParameter r n →
      |Real.log ‖signedKernel (-1) r b A z 0 n (-(largeScale r n : ℂ) * (t : ℂ))‖ -
        Real.log (commonScale r b A z n) - largeScale r n * ((r : ℝ) * saddleScale r A z)| ≤
        C * (largeScale r n * smallParameter r n) := by
  let c := saddleScale r A z
  have hc : 0 < c := saddleScale_pos hA hz
  obtain ⟨C, hC, hb⟩ := uniform_log_norm_lateralKernel_real_window (T := 2 * c) hr hA hz (by positivity) b
  obtain ⟨L, hL, hLip⟩ := realSaddlePhase_local_lipschitz hc
  have ht : Tendsto (fun n => |E| * smallParameter r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (smallParameter_tendsto (by omega : 0 < r)).const_mul |E|
  refine ⟨C + (r : ℝ) * L * |E|, by positivity, ?_⟩
  filter_upwards [hb, ht.eventually_lt_const (half_pos hc),
    (largeScale_tendsto (by omega : 1 < r)).eventually (eventually_ge_atTop (4 / c))]
    with n hn hsmall hRbound t hdist
  have hε : 0 ≤ smallParameter r n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hd : |t - c| ≤ |E| * smallParameter r n := hdist.trans
    (mul_le_mul_of_nonneg_right (le_abs_self E) hε)
  have htc : t ∈ Icc (c / 2) (3 * c / 2) := by
    have h := abs_le.mp hd
    constructor <;> linarith
  have htpos : 0 < t := (half_pos hc).trans_le htc.1
  have hR : 0 < largeScale r n := (div_pos (by norm_num) hc).trans_le hRbound
  have hRt : 2 ≤ largeScale r n * t := by
    have h := (div_le_iff₀ hc).mp hRbound
    nlinarith [mul_le_mul_of_nonneg_left htc.1 hR.le]
  have hp := hn t htpos (by linarith [htc.2]) hRt
  have hphase := (hLip t htc).trans (mul_le_mul_of_nonneg_left hd hL)
  have hphaseR : |largeScale r n * ((r : ℝ) * (realSaddlePhase c t - c))| ≤
      largeScale r n * ((r : ℝ) * (L * (|E| * smallParameter r n))) := by
    rw [abs_mul, abs_of_pos hR, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hphase (Nat.cast_nonneg _)) hR.le
  calc
    _ = |(Real.log ‖signedKernel (-1) r b A z 0 n (-(largeScale r n : ℂ) * (t : ℂ))‖ -
        Real.log (commonScale r b A z n) - largeScale r n * ((r : ℝ) * realSaddlePhase c t)) +
        largeScale r n * ((r : ℝ) * (realSaddlePhase c t - c))| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ C * (largeScale r n * smallParameter r n) +
        largeScale r n * ((r : ℝ) * (L * (|E| * smallParameter r n))) := add_le_add hp hphaseR
    _ = _ := by ring

namespace LateralLocalData

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

theorem saddleKernel_growth (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z) (b : ℕ) :
    ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      |Real.log ‖D.saddleKernel b n‖ - Real.log (commonScale r b A z (D.localData.index n)) -
        largeScale r (D.localData.index n) * ((r : ℝ) * saddleScale r A z)| ≤
        C * (largeScale r (D.localData.index n) * smallParameter r (D.localData.index n)) := by
  obtain ⟨C, hC, hb⟩ := uniform_lateralKernel_near_real_saddle hr hA hz b D.family.errorConstant
  refine ⟨C, hC, ?_⟩
  filter_upwards [D.localData.index_tendsto.eventually hb, D.eventually_center_real] with n hn hcn
  have hd : |-(D.localData.center n).re - saddleScale r A z| ≤
      D.family.errorConstant * smallParameter r (D.localData.index n) := by
    have h := D.family.displacement (n + D.localData.shift)
    have hre := Complex.abs_re_le_norm (D.localData.center n - (-(saddleScale r A z : ℂ)))
    have he : |-(D.localData.center n).re - saddleScale r A z| =
        |(D.localData.center n - (-(saddleScale r A z : ℂ))).re| := by
      simp only [Complex.ofReal_re, Complex.add_re, sub_neg_eq_add]
      rw [show -(D.localData.center n).re - saddleScale r A z = -((D.localData.center n).re + saddleScale r A z) by ring, abs_neg]
    rw [he]
    exact hre.trans h
  have hp := hn (-(D.localData.center n).re) hd
  have he : -(largeScale r (D.localData.index n) : ℂ) * ((-(D.localData.center n).re : ℝ) : ℂ) =
      (largeScale r (D.localData.index n) : ℂ) * D.localData.center n := by
    calc
      _ = (largeScale r (D.localData.index n) : ℂ) * ((D.localData.center n).re : ℂ) := by
        rw [Complex.ofReal_neg]
        ring
      _ = _ := congrArg (fun w : ℂ => (largeScale r (D.localData.index n) : ℂ) * w) hcn.symm
  rw [he] at hp
  exact hp

end LateralLocalData
end ThisWork
