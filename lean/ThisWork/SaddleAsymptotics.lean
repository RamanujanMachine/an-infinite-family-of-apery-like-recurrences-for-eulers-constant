module

public import ThisWork.SaddleVectorGrowth
public import ThisWork.CanonicalBranches
public import ThisWork.LateralOriginalMoments
public import ThisWork.SaddleModelGrowth
public import ThisWork.SaddleKernelGrowth

/-! One saddle-extraction interface for every original Fourier branch,
including the negative-real saddle in even rank. -/

@[expose] public section
namespace ThisWork

open Set Filter
open scoped Topology OnePoint

/-- Scalar growth and normalized moment extraction at one limiting saddle. -/
structure SaddleAsymptotics (r : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ) (j : ℤ) (ζ : ℂ) where
  normalizer : ℕ → ℂ
  moments : ∀ k : Fin r, Tendsto (fun n => normalizer n *
    powerMomentTransform r n (branchIntegral r 0 A z j n) k) atTop (𝓝 (ζ ^ k.val))
  rank_ge_three : 3 ≤ r
  scalar_growth : HasLogNormGrowth r (commonScale r 0 A z) (-(r : ℝ) * ζ.re)
    (fun n => branchIntegral r 0 A z j n ⟨0, by omega⟩)

namespace SaddleAsymptotics

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} {j : ℤ} {ζ : ℂ}
    (D : SaddleAsymptotics r A z j ζ)

include D

theorem zeroth_tendsto (hr : 0 < r) :
    Tendsto (fun n => D.normalizer n * branchIntegral r 0 A z j n ⟨0, hr⟩)
      atTop (𝓝 1) := by
  simpa only [powerMomentTransform, LinearMap.coe_mk, AddHom.coe_mk,
    pow_zero, inv_one, one_mul] using D.moments ⟨0, hr⟩

theorem eventually_normalizer_ne_zero : ∀ᶠ n : ℕ in atTop, D.normalizer n ≠ 0 := by
  filter_upwards [(D.zeroth_tendsto (by have hr := D.rank_ge_three; omega)).eventually
    (isOpen_ne.mem_nhds one_ne_zero)] with n hn
  exact (mul_ne_zero_iff.mp hn).1

theorem eventually_zeroth_ne_zero (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, branchIntegral r 0 A z j n ⟨0, hr⟩ ≠ 0 := by
  filter_upwards [(D.zeroth_tendsto hr).eventually (isOpen_ne.mem_nhds one_ne_zero)] with n hn
  exact (mul_ne_zero_iff.mp hn).2

/-- The arbitrary common normalizer cancels, giving normalization by the
actual zeroth integral coordinate. -/
theorem normalized_moments (hr : 0 < r) (k : Fin r) :
    Tendsto (fun n => powerMomentTransform r n (branchIntegral r 0 A z j n) k /
      branchIntegral r 0 A z j n ⟨0, hr⟩) atTop (𝓝 (ζ ^ k.val)) := by
  have h := (D.moments k).div (D.zeroth_tendsto hr) one_ne_zero
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [D.eventually_normalizer_ne_zero, D.eventually_zeroth_ne_zero hr] with n hn hn0
  simp only [Pi.div_apply]
  field_simp

/-- Vector growth is a consequence of scalar growth and the normalized
power moments, with the polynomial loss absorbed at the theorem's error scale. -/
theorem growth : HasLogNormGrowth r (commonScale r 0 A z) (-(r : ℝ) * ζ.re)
    (branchIntegral r 0 A z j) := by
  apply vector_growth_of_normalized_moments D.rank_ge_three D.scalar_growth (branchIntegral r 0 A z j) ζ
  intro k
  simpa only [div_eq_mul_inv, mul_comm] using D.normalized_moments (by have h := D.rank_ge_three; omega) k

/-- Scalar growth is read directly from the saddle normalizer. -/
theorem zeroth_growth (hr : 3 ≤ r) :
    HasLogNormGrowth r (commonScale r 0 A z) (-(r : ℝ) * ζ.re)
      (fun n => branchIntegral r 0 A z j n ⟨0, by omega⟩) := D.scalar_growth

/-- Undo the exact moment recentering. This is the normalized Vandermonde
column for the original moments `(bn-x)^k`, with arbitrary equal slope `b`. -/
theorem normalized_recentered_moments (hr : 0 < r) (hA : ∀ i, 0 < A i)
    (b : ℕ) (k : Fin r) :
    Tendsto (fun n => powerMomentTransform r n
      (translateMoments r (-(b : ℂ) * n) (branchIntegral r b A z j n)) k /
        branchIntegral r b A z j n ⟨0, hr⟩) atTop (𝓝 (ζ ^ k.val)) := by
  apply (D.normalized_moments hr k).congr'
  apply Eventually.of_forall
  intro n
  let c := Complex.exp ((Real.log z : ℂ) * (-(b : ℂ) * n))
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  have he := branchIntegral_change_center hr hA 0 b z j n
  simp only [Nat.cast_zero, zero_sub] at he
  have ht := congrArg (fun v : Fin r → ℂ => powerMomentTransform r n v k) he
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at ht
  have h0 := congrArg (fun v : Fin r → ℂ => v ⟨0, hr⟩) he
  have hz0 : translateMoments r (-(b : ℂ) * n) (branchIntegral r b A z j n) ⟨0, hr⟩ =
      branchIntegral r b A z j n ⟨0, hr⟩ := by simp [translateMoments]
  simp only [Pi.smul_apply, smul_eq_mul, hz0] at h0
  dsimp only
  rw [ht, h0]
  change (c * _) / (c * _) = _
  exact mul_div_mul_left _ _ hc

end SaddleAsymptotics

/-- Contour reductions supply only local moments and the kernel growth;
normalization, deindexing, and scalar growth are assembled once. -/
private theorem saddle_asymptotics_of_model {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} {j label : ℤ} {ζ : ℂ} {δ : ℝ}
    {equation : ℕ → ℂ → OnePoint ℕ → ℂ} {S : CompactSaddleFamily r A z label ζ δ equation}
    {v curvature : ℂ} (D : S.LocalParabolicData v curvature) (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0)
    {K : ℕ → ℂ} (hK : ∀ᶠ n : ℕ in atTop, K n ≠ 0)
    (hgrowth : ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      |Real.log ‖K n‖ - Real.log (commonScale r 0 A z (D.index n)) -
        (-(r : ℝ) * ζ.re) * largeScale r (D.index n)| ≤
          C * (largeScale r (D.index n) * smallParameter r (D.index n)))
    (hmoments : ∀ k : Fin r, Tendsto (fun n => D.normalizer c K n *
      powerMomentTransform r (D.index n) (branchIntegral r 0 A z j (D.index n)) k)
        atTop (𝓝 (ζ ^ k.val))) : Nonempty (SaddleAsymptotics r A z j ζ) := by
  exact ⟨{
    normalizer := fun n => D.normalizer c K (n - D.offset)
    moments := fun k => D.tendsto_deindex
      (f := fun m n => D.normalizer c K n * powerMomentTransform r m (branchIntegral r 0 A z j m) k)
      (hmoments k)
    rank_ge_three := hr
    scalar_growth := by
      apply (D.normalizer_inverse_growth hr hv hc hK _ _ hgrowth).of_normalized_tendsto_one hr
      have hz := D.tendsto_deindex
        (f := fun m n => D.normalizer c K n * powerMomentTransform r m
          (branchIntegral r 0 A z j m) ⟨0, by omega⟩) (hmoments ⟨0, by omega⟩)
      simpa only [inv_inv, powerMomentTransform, LinearMap.coe_mk, AddHom.coe_mk,
        pow_zero, inv_one, one_mul] using hz }⟩

private theorem evenBoundary_saddle_asymptotics {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (half : ℕ) (heven : r = 2 * half) :
    Nonempty (SaddleAsymptotics r A z half (-(saddleScale r A z : ℂ))) := by
  obtain ⟨D⟩ := exists_lateralLocalData hr hA hz
  have hc : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  apply saddle_asymptotics_of_model hr D.localData one_ne_zero
    (mul_ne_zero (inv_ne_zero hc) (pow_ne_zero r hc))
    (Eventually.of_forall (D.saddleKernel_ne_zero hA 0)) ?_
    (fun k => by simpa only [LateralLocalData.localNormalizer] using
      D.local_normalized_originalMoment_tendsto hr hA hz half heven k)
  obtain ⟨C, hC, hb⟩ := D.saddleKernel_growth hr hA hz 0
  refine ⟨C, hC, hb.mono (fun n hn => ?_)⟩
  simpa only [Complex.neg_re, Complex.ofReal_re, neg_mul_neg, mul_comm (largeScale r (D.localData.index n))] using hn

/-- Saddle asymptotics for all branches. Only the contour reduction at `-1`
requires a separate case; the resulting moment and growth interface is common. -/
theorem branch_saddle_asymptotics {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z) (k : Fin r) :
    Nonempty (SaddleAsymptotics r A z (branchLabel r k)
      ((saddleScale r A z : ℂ) * Phase.rho (branchAngle r k))) := by
  by_cases hcut : 2 * (r / 2) = r ∧ k.val = 0
  · have hθ : branchAngle r k = -Real.pi := by
      have hk : k = ⟨0, by omega⟩ := Fin.ext hcut.2
      rw [hk]
      exact even_branchAngle_zero (by omega : 0 < r) hcut.1.symm
    have hρ : Phase.rho (-Real.pi) = -1 := by
      simp only [Phase.rho, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    simpa only [branchLabel, hcut.2, Nat.cast_zero, sub_zero, hθ, hρ, mul_neg_one] using
      evenBoundary_saddle_asymptotics hr hA hz (r / 2) hcut.1.symm
  · have hk : 2 * (r / 2) < r ∨ 0 < k.val := by omega
    have hθ := branchAngle_mem_principal (by omega : 0 < r) k hk
    obtain ⟨D⟩ := exists_offCutLocalData hr hA hz (branchLabel r k) hθ
      (branchAngle_relation (by omega : 0 < r) k)
    have hc : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ≠ 0 := inv_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    simpa only [D.saddle_eq] using saddle_asymptotics_of_model hr D.localData D.tangent_ne_zero hc
      (D.eventually_saddleKernel_ne_zero (by omega) hA 0) (D.saddleKernel_growth hr hA hz 0)
      (fun k => by simpa only [D.saddle_eq, OffCutLocalData.localNormalizer] using D.local_normalized_originalMoment_tendsto hr hA hz k)

end ThisWork
