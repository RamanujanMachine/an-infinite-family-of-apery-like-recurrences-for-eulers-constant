module

public import ThisWork.OffCutGlobalRemainder

/-! Gaussian-normalized moment limits on the full off-cut parabolic contour,
including its infinite tails. -/

@[expose] public section
namespace ThisWork.OffCutLocalData

open Set Filter Metric
open scoped Topology

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z θ : ℝ} {j : ℤ} (D : OffCutLocalData r A z j θ)

noncomputable def normalizedGlobalMoment (B : ℝ) (b k n : ℕ) : ℂ :=
  D.localData.gaussianFactor n *
    (parabolicPowerMoment r b A z j (D.localData.index n) k D.a B (D.translation n) / D.saddleKernel b n)

theorem exists_normalizedGlobalMoment_tendsto (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) :
    ∃ B > 0, Tendsto (D.normalizedGlobalMoment B b k) atTop
      (𝓝 (((saddleScale r A z : ℂ) * Phase.rho θ) ^ k)) := by
  obtain ⟨B, hB, g, hg, C, _, hrem⟩ := D.exists_full_moment_remainder_bound hr hA hz b k
  refine ⟨B, hB, ?_⟩
  have ht := D.localData.normalized_modelMoment_tendsto (by omega) D.tangent_ne_zero k
    (D.eventually_saddleKernel_ne_zero (by omega) hA b)
    (D.localData.eventually_localKernelMoment_eq_phase (by omega) hA D.disk_slit b k)
    hg (C := C) (P := fun n => parabolicPowerMoment r b A z j (D.localData.index n) k D.a B (D.translation n)) ?_
  · change Tendsto (fun n => D.localData.gaussianFactor n *
        (parabolicPowerMoment r b A z j (D.localData.index n) k D.a B (D.translation n) / D.saddleKernel b n))
        atTop (𝓝 (((saddleScale r A z : ℂ) * Phase.rho θ)^k))
    simpa only [D.saddle_eq] using ht
  · filter_upwards [hrem, D.eventually_saddleKernel_ne_zero (by omega) hA b] with n hn hK
    rw [norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hK)).mpr
    change ‖parabolicPowerMoment r b A z j (D.localData.index n) k D.a B (D.translation n) -
      D.localData.localKernelMoment b (D.localData.index n) (D.localData.center n) k‖ ≤
        (C * Real.exp (-g * largeScale r (D.localData.index n))) * ‖D.saddleKernel b n‖
    have h : ‖parabolicPowerMoment r b A z j (D.localData.index n) k D.a B (D.translation n) -
      D.localData.localKernelMoment b (D.localData.index n) (D.localData.center n) k‖ ≤
        C * ‖D.saddleKernel b n‖ * Real.exp (-g * largeScale r (D.localData.index n)) := hn
    nlinarith

end ThisWork.OffCutLocalData
