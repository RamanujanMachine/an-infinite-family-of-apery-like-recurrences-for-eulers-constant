module

public import ThisWork.BoundarySaddleData
public import ThisWork.SaddleVectorGrowth

/-! One saddle-extraction interface for every original Fourier branch,
including the negative-real saddle in even rank. -/

@[expose] public section
namespace ThisWork

open Set Filter
open scoped Topology

/-- Growth and normalized moment extraction at one limiting saddle. -/
structure SaddleAsymptotics (r : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ) (j : ℤ) (ζ : ℂ) where
  normalizer : ℕ → ℂ
  eventually_normalizer_ne_zero : ∀ᶠ n : ℕ in atTop, normalizer n ≠ 0
  moments : ∀ k : Fin r, Tendsto (fun n => normalizer n *
    powerMomentTransform r n (branchIntegral r 0 A z j n) k) atTop (𝓝 (ζ ^ k.val))
  growth : HasLogNormGrowth r (commonScale r 0 A z) (-(r : ℝ) * ζ.re)
    (branchIntegral r 0 A z j)

namespace SaddleAsymptotics

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} {j : ℤ} {ζ : ℂ}
    (D : SaddleAsymptotics r A z j ζ)

include D

theorem zeroth_tendsto (hr : 0 < r) :
    Tendsto (fun n => D.normalizer n * branchIntegral r 0 A z j n ⟨0, hr⟩)
      atTop (𝓝 1) := by
  simpa only [powerMomentTransform, LinearMap.coe_mk, AddHom.coe_mk,
    pow_zero, inv_one, one_mul] using D.moments ⟨0, hr⟩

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

/-- The scalar zeroth coordinate has the same exponential rate as the vector. -/
theorem zeroth_growth (hr : 3 ≤ r) :
    HasLogNormGrowth r (commonScale r 0 A z) (-(r : ℝ) * ζ.re)
      (fun n => branchIntegral r 0 A z j n ⟨0, by omega⟩) := by
  let zero : Fin r := ⟨0, by omega⟩
  let L : Fin r → ℂ := fun k => ζ ^ k.val
  let M := ‖L‖ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hconv : Tendsto (fun n => fun k : Fin r =>
      powerMomentTransform r n (branchIntegral r 0 A z j n) k /
        branchIntegral r 0 A z j n zero) atTop (𝓝 L) :=
    tendsto_pi_nhds.mpr (fun k => D.normalized_moments (by omega) k)
  apply D.growth.of_polynomial_lower_bound hr hM (r - 1)
  filter_upwards [D.eventually_zeroth_ne_zero (by omega),
    hconv.norm.eventually_lt_const (lt_add_one ‖L‖),
    (largeScale_tendsto (by omega : 1 < r)).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with n hn0 hnB hnR hn1
  refine ⟨norm_le_pi_norm _ zero, ?_⟩
  have hcomponents (k : Fin r) :
      ‖(branchIntegral r 0 A z j n zero)⁻¹ * powerMomentTransform r n (branchIntegral r 0 A z j n) k‖ ≤ M := by
    simpa only [div_eq_mul_inv, mul_comm] using (norm_le_pi_norm _ k).trans hnB.le
  have hv := norm_vector_le_of_normalized_power_moments (by omega : 0 < r) hn1 hnR
    hM.le (inv_ne_zero hn0) (branchIntegral r 0 A z j n) hcomponents
  simpa only [inv_inv, mul_comm M] using hv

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

/-- The exceptional Fourier branch satisfies the same saddle interface. -/
private theorem evenBoundary_saddle_asymptotics {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (half : ℕ) (hrh : r = 2 * half) :
    Nonempty (SaddleAsymptotics r A z half (-(saddleScale r A z : ℂ))) := by
  obtain ⟨hS, hm⟩ := evenBoundary_scalar_and_moments hr hA hz half hrh
  let S (n : ℕ) := (2 * (Real.pi : ℂ) * Complex.I) ^ (r - 1) * boundaryScalar r A z n
  have hg := vector_growth_of_normalized_moments hr hS (branchIntegral r 0 A z half)
    (-(saddleScale r A z : ℂ)) hm
  refine ⟨{
    normalizer := fun n => (S n)⁻¹
    eventually_normalizer_ne_zero := hS.choose_spec.2.mono
      (fun _ hn => inv_ne_zero (norm_pos_iff.mp hn.1))
    moments := hm
    growth := ?_ }⟩
  simpa only [Complex.neg_re, Complex.ofReal_re, mul_neg, neg_mul, neg_neg] using hg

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
    refine ⟨{
      normalizer := D.normalizingScalar
      eventually_normalizer_ne_zero := D.eventually_normalizingScalar_ne_zero (by omega) hA
      moments := D.normalized_originalMoment_tendsto hr hA hz
      growth := ?_ }⟩
    have hg := D.zeroCenter_logNorm_growth hr hA hz
    obtain ⟨C, hC, hb⟩ := hg
    refine ⟨C, hC, hb.mono (fun n hn => ⟨hn.1, ?_⟩)⟩
    have heq : -(r : ℝ) * ((saddleScale r A z : ℂ) * Phase.rho (branchAngle r k)).re *
        largeScale r n = -(largeScale r n * ((r : ℝ) * saddleScale r A z *
          (Phase.rho (branchAngle r k)).re)) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [heq, sub_neg_eq_add]
    exact hn.2

end ThisWork
