module

public import ThisWork.PowerMomentReference

/-! Moment limits for the actual defining integral vector. The common
normalizer is independent of the moment index; the coordinate change is a
diagonal power scaling. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric
open scoped Topology

noncomputable def powerMomentTransform (r n : ℕ) : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) where
  toFun v k := ((-(largeScale r n : ℂ)) ^ k.val)⁻¹ * v k
  map_add' := by intro v w; funext k; simp only [Pi.add_apply, mul_add]
  map_smul' := by intro c v; funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

namespace OffCutLocalData

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z θ : ℝ} {j : ℤ} (D : OffCutLocalData r A z j θ)

noncomputable def localNormalizer (n : ℕ) : ℂ :=
  D.localData.normalizer (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (D.saddleKernel 0) n

noncomputable def normalizingScalar (n : ℕ) : ℂ := D.localNormalizer (n - D.localData.offset)

theorem eventually_localNormalizer_ne_zero (hr : 1 < r) (hA : ∀ i, 0 < A i) :
    ∀ᶠ n : ℕ in atTop, D.localNormalizer n ≠ 0 := by
  exact D.localData.eventually_normalizer_ne_zero hr D.tangent_ne_zero
    (inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero))
    (D.eventually_saddleKernel_ne_zero (by omega) hA 0)

theorem local_normalized_originalMoment_tendsto (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (k : Fin r) :
    Tendsto (fun n => D.localNormalizer n *
      powerMomentTransform r (D.localData.index n) (branchIntegral r 0 A z j (D.localData.index n)) k) atTop
      (𝓝 (((saddleScale r A z : ℂ) * Phase.rho θ) ^ k.val)) := by
  obtain ⟨B, hB, hlim⟩ := D.exists_normalizedGlobalMoment_tendsto hr hA hz 0 k.val
  apply hlim.congr'
  filter_upwards [D.eventually_zeroCenter_branchIntegral_eq_powerMoment (by omega : 1 < r) hA hB,
    D.eventually_saddleKernel_ne_zero (by omega : 0 < r) hA 0,
    ((largeScale_tendsto (show 1 < r by omega)).comp D.localData.index_tendsto).eventually
      (eventually_gt_atTop (0 : ℝ))] with n hn hnK hR
  have hRc : (largeScale r (D.localData.index n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < largeScale r (D.localData.index n) from hR).ne'
  have hcf : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ≠ 0 := inv_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hpow : (-(largeScale r (D.localData.index n) : ℂ)) ^ k.val ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hR.ne'))
  change _ = D.localNormalizer n *
    (((-(largeScale r (D.localData.index n) : ℂ)) ^ k.val)⁻¹ * branchIntegral r 0 A z j (D.localData.index n) k)
  rw [hn k]
  dsimp only [normalizedGlobalMoment, localNormalizer, CompactSaddleFamily.LocalParabolicData.gaussianFactor,
    CompactSaddleFamily.LocalParabolicData.normalizer]
  dsimp only [CompactSaddleFamily.LocalParabolicData.index] at hRc hpow ⊢
  field_simp [hcf, hRc, hnK, hpow]

theorem normalized_originalMoment_tendsto (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (k : Fin r) :
    Tendsto (fun n => D.normalizingScalar n *
      powerMomentTransform r n (branchIntegral r 0 A z j n) k) atTop
      (𝓝 (((saddleScale r A z : ℂ) * Phase.rho θ) ^ k.val)) := by
  exact D.localData.tendsto_deindex (f := fun m n => D.localNormalizer n *
    powerMomentTransform r m (branchIntegral r 0 A z j m) k)
    (D.local_normalized_originalMoment_tendsto hr hA hz k)

theorem eventually_normalizingScalar_ne_zero (hr : 1 < r) (hA : ∀ i, 0 < A i) :
    ∀ᶠ n : ℕ in atTop, D.normalizingScalar n ≠ 0 := by
  exact D.localData.eventually_deindex (P := fun _ n => D.localNormalizer n ≠ 0)
    (D.eventually_localNormalizer_ne_zero hr hA)

end OffCutLocalData
end ThisWork
