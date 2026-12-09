module

public import ThisWork.LateralLocalData
public import ThisWork.SaddleKernelGrowth

/-! Evaluate the reflected kernel at the negative real anchor and transfer
its logarithmic normalization to the exact saddle. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric
open scoped Topology OnePoint

theorem uniform_lateralKernel_near_saddle {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z) (b : ℕ) (E : ℝ) :
    ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℂ,
      ‖s - (-(saddleScale r A z : ℂ))‖ ≤ E * smallParameter r n →
      |Real.log ‖signedKernel (-1) r b A z 0 n ((largeScale r n : ℂ) * s)‖ -
        Real.log (commonScale r b A z n) - largeScale r n * ((r : ℝ) * saddleScale r A z)| ≤
        C * (largeScale r n * smallParameter r n) := by
  let c := saddleScale r A z
  let a : ℂ := -(c : ℂ)
  have hc : 0 < c := saddleScale_pos hA hz
  have hε : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1 := Or.inr rfl
  have hslit : ((-1 : ℤ) : ℂ) * a ∈ Complex.slitPlane := by
    simpa [a] using Complex.mem_slitPlane_iff.mpr
      (Or.inl (show 0 < (c : ℂ).re by simpa using hc))
  obtain ⟨C, hC, ha⟩ := uniform_log_norm_signedKernel_anchor hε hr hA hz hc b 0
  obtain ⟨D, hD, htransfer⟩ := uniform_signedKernelPhaseError_anchor_translation hε hr hA hc b z 0
  obtain ⟨d, hd, L, hL, hlip⟩ := exists_local_signedPhase_lipschitz (-1) r A z 0 hslit
  have hp : (signedPhase (-1) r A z 0 a).re = (r : ℝ) * c := by
    have hzero : signedLimit (-1) r A z 0 a = 0 := lateralLimit_saddle (by omega) hA hz
    simp [signedPhase, hzero, a, Complex.mul_re, mul_comm]
  have hsmall := ((smallParameter_tendsto (by omega : 0 < r)).const_mul E).eventually_lt_const
    (by simpa only [mul_zero] using lt_min hd (show 0 < c / 8 by positivity))
  refine ⟨C + D + |E| * L, by positivity, ?_⟩
  filter_upwards [ha, htransfer, hsmall] with n hn ht hs s hdist
  let R := largeScale r n
  let e := smallParameter r n
  have hR : 0 ≤ R := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have he : 0 ≤ e := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsd : s ∈ ball a d := by
    rw [mem_ball, dist_eq_norm]
    exact hdist.trans_lt (hs.trans_le (min_le_left _ _))
  have htrans := ht (s-a) ((hdist.trans_lt (hs.trans_le (min_le_right _ _))).le)
  have hsum : a + (s - a) = s := by ring
  have htrans' : |signedKernelPhaseError (-1) r b A z 0 n s -
      signedKernelPhaseError (-1) r b A z 0 n a| ≤ D * (R*e) := by
    simpa [a, hsum] using htrans
  have hanchor : |signedKernelPhaseError (-1) r b A z 0 n a -
      Real.log (commonScale r b A z n)| ≤ C * (R*e) := by
    have h := hn
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at h
    dsimp only [signedKernelPhaseError]
    convert h using 1
    congr 1
    ring
  have hchange : |R * ((signedPhase (-1) r A z 0 s).re - (r : ℝ)*c)| ≤ |E| * L*(R*e) := by
    rw [abs_mul, abs_of_nonneg hR, ← hp, ← Complex.sub_re]
    apply (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hR).trans
    have hdist' := hdist.trans (mul_le_mul_of_nonneg_right (le_abs_self E) he)
    calc
      _ ≤ R * ((|E| * e) * L) := mul_le_mul_of_nonneg_left
        ((hlip s hsd).trans (mul_le_mul_of_nonneg_right hdist' hL)) hR
      _ = _ := by ring
  change |Real.log ‖signedKernel (-1) r b A z 0 n ((R : ℂ) * s)‖ -
    Real.log (commonScale r b A z n) - R*((r : ℝ)*c)| ≤ _
  let G := signedKernelPhaseError (-1) r b A z 0 n
  have hid : Real.log ‖signedKernel (-1) r b A z 0 n ((R : ℂ) * s)‖ -
      Real.log (commonScale r b A z n) - R*((r : ℝ)*c) =
      (G s-G a) + (G a-Real.log (commonScale r b A z n)) +
        R*((signedPhase (-1) r A z 0 s).re-(r : ℝ)*c) := by
    dsimp only [G, signedKernelPhaseError, R]
    ring
  rw [hid]
  exact (abs_add_le _ _).trans (by
    have h := (abs_add_le (G s-G a) (G a-Real.log (commonScale r b A z n))).trans
      (add_le_add htrans' hanchor)
    nlinarith only [h, hchange])

theorem uniform_lateralKernel_near_real_saddle {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z) (b : ℕ) (E : ℝ) :
    ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      |t - saddleScale r A z| ≤ E * smallParameter r n →
      |Real.log ‖signedKernel (-1) r b A z 0 n (-(largeScale r n : ℂ) * (t : ℂ))‖ -
        Real.log (commonScale r b A z n) - largeScale r n * ((r : ℝ) * saddleScale r A z)| ≤
        C * (largeScale r n * smallParameter r n) := by
  obtain ⟨C, hC, h⟩ := uniform_lateralKernel_near_saddle hr hA hz b E
  refine ⟨C, hC, h.mono fun n hn t ht => ?_⟩
  have he := hn (-(t : ℂ)) (by simpa only [← Complex.ofReal_neg, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, neg_sub_neg, abs_sub_comm] using ht)
  simpa only [mul_neg, neg_mul] using he

namespace LateralLocalData

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

theorem saddleKernel_growth (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z) (b : ℕ) :
    ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      |Real.log ‖D.saddleKernel b n‖ - Real.log (commonScale r b A z (D.localData.index n)) -
        largeScale r (D.localData.index n) * ((r : ℝ) * saddleScale r A z)| ≤
        C * (largeScale r (D.localData.index n) * smallParameter r (D.localData.index n)) := by
  obtain ⟨C, hC, hb⟩ := uniform_lateralKernel_near_saddle hr hA hz b D.family.errorConstant
  refine ⟨C, hC, (D.localData.index_tendsto.eventually hb).mono fun n hn => ?_⟩
  exact hn (D.localData.center n) (D.family.displacement (n + D.localData.shift))

end LateralLocalData
end ThisWork
