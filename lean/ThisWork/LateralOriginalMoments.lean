module

public import ThisWork.LateralBankLimits
public import ThisWork.LateralOriginalFinite
public import ThisWork.OriginalMomentLimits
public import ThisWork.MomentTranslation

/-! Moment limits for the original exceptional Fourier branch. The exact
Hankel widening retains both banks and the right connector. -/

@[expose] public section
namespace ThisWork

open Set Filter MeasureTheory
open scoped Topology

noncomputable def scaledKernel (r b : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ) (j : ℤ) (n k : ℕ) (x : ℂ) : ℂ :=
  (x / (largeScale r n : ℂ))^k * kernel r b A z j n x

theorem scaledKernel_eq_weighted {r : ℕ} {A : Fin (r - 1) → ℝ}
    (b : ℕ) (z : ℝ) (j : ℤ) (n k : ℕ) (x : ℂ) :
    scaledKernel r b A z j n k x =
      ((-(largeScale r n : ℂ))^k)⁻¹ * ((-x)^k * kernel r b A z j n x) := by
  dsimp only [scaledKernel]
  rw [div_pow, div_eq_mul_inv, neg_pow, neg_pow, mul_inv_rev]
  have hs : ((-1 : ℂ)^k)⁻¹ * (-1)^k = 1 := inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0))
  linear_combination -(x^k * ((largeScale r n : ℂ)^k)⁻¹ * kernel r b A z j n x) * hs

theorem integrableOn_scaledKernel_horizontal {r : ℕ} (hr : 0 < r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (b k n : ℕ) (z : ℝ) (j : ℤ)
    {v : ℝ} (hv : 1 ≤ |v|) :
    IntegrableOn (fun u : ℝ => scaledKernel r b A z j n k ((u : ℂ) + (v : ℂ) * Complex.I))
      (Iic (1 / 2 : ℝ)) := by
  have hi := integrableOn_weighted_kernel_horizontal hr hA 0 z j n k
    (right := 1 / 2) (fun i => by nlinarith [hA i, Nat.cast_nonneg (α := ℝ) n]) hv
  simp only [Nat.cast_zero, zero_mul, zero_sub] at hi
  apply ((hi.const_mul (Complex.exp ((Real.log z : ℂ) * (((b : ℂ) - 0) * n)))).const_mul
    (((-(largeScale r n : ℂ))^k)⁻¹)).congr
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [scaledKernel_eq_weighted, kernel_change_center r b 0]
  ring_nf

namespace LateralLocalData

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

theorem original_bank_eq_periodic
    (half : ℕ) (heven : r = 2 * half) (b k n : ℕ) {v : ℝ} (hv : 1 ≤ |v|) :
    (∫ u in Iic (1 / 2 : ℝ), scaledKernel r b A z half (D.localData.index n) k ((u : ℂ) + (v : ℂ) * Complex.I)) =
      (2 * (Real.pi : ℂ) * Complex.I)^r * D.periodicBankMoment b k n v := by
  rw [periodicBankMoment, ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have hv0 : v ≠ 0 := by intro he; simp only [he, abs_zero] at hv; linarith
  have hx : ((u : ℂ) + (v : ℂ) * Complex.I).im ≠ 0 := by simpa using hv0
  change (((u : ℂ) + (v : ℂ) * Complex.I) / (largeScale r (D.localData.index n) : ℂ))^k *
    kernel r b A z half (D.localData.index n) ((u : ℂ) + (v : ℂ) * Complex.I) = _
  rw [kernel_eq_lateralKernel half heven b A z (D.localData.index n) hx]
  dsimp only [bankIntegrand, bankMultiplier]
  ring

/-- After normalization, the original Hankel integral is its leading smooth
lower bank plus one negligible remainder. The remainder retains both periodic
corrections and the right connector. -/
theorem normalized_mesoscopic_remainder_tendsto (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (half : ℕ) (heven : r = 2 * half) (b k : ℕ) :
    Tendsto (fun n => D.realNormalizer b n *
      (asymmetricHankelIntegral (1 / 2) (-D.bankHeight n) (D.bankHeight n)
        (scaledKernel r b A z half (D.localData.index n) k) -
          (2 * (Real.pi : ℂ) * Complex.I)^r * D.bankMoment b k n (-D.bankHeight n))) atTop (𝓝 0) := by
  have hh := ((mesoscopicHeight_tendsto (by omega : 1 < r)).comp D.localData.index_tendsto).eventually
    (eventually_ge_atTop (1 : ℝ))
  have hlow : ∀ᶠ n : ℕ in atTop, 1 ≤ |-D.bankHeight n| ∧ |-D.bankHeight n| ≤ D.bankHeight n := by
    filter_upwards [hh] with n hn
    change 1 ≤ D.bankHeight n at hn
    have h := D.bankHeight_nonneg n
    rw [abs_neg, abs_of_nonneg h]
    exact ⟨hn, le_rfl⟩
  have hhigh : ∀ᶠ n : ℕ in atTop, 1 ≤ |D.bankHeight n| ∧ |D.bankHeight n| ≤ D.bankHeight n := by
    filter_upwards [hlow] with n hn
    simpa only [abs_neg] using hn
  have ht := (((D.lower_periodic_bank_error hr hA hz b k).const_mul
    ((2 * (Real.pi : ℂ) * Complex.I)^r))).add
      (D.originalConnector_vanish hr hA hz b k half)
  have ht' := (ht.sub ((D.upper_periodic_bank_vanish hr hA hz b k).const_mul
      ((2 * (Real.pi : ℂ) * Complex.I)^r)))
  simp only [add_zero, sub_zero, mul_zero] at ht'
  apply ht'.congr'
  filter_upwards [hlow, hhigh] with n hnlo hnhi
  rw [asymmetricHankelIntegral,
    D.original_bank_eq_periodic half heven b k n hnlo.1,
    D.original_bank_eq_periodic half heven b k n hnhi.1]
  change _ = D.realNormalizer b n * ((_ + D.originalConnector b k half n - _) -
    (2 * (Real.pi : ℂ) * Complex.I)^r * D.bankMoment b k n (-D.bankHeight n))
  ring

/-- Flatten the smooth lower bank including its connector at `Re x = 1/2`. -/
theorem normalized_mesoscopic_real_remainder_tendsto (hr : 3 ≤ r)
    (hA : ∀ i, 0 < A i) (hz : 0 < z) (half : ℕ) (heven : r = 2 * half) (b k : ℕ) :
    Tendsto (fun n => D.realNormalizer b n *
      (asymmetricHankelIntegral (1 / 2) (-D.bankHeight n) (D.bankHeight n)
        (scaledKernel r b A z half (D.localData.index n) k) -
          (2 * (Real.pi : ℂ) * Complex.I)^r * lateralRealMoment r b A z (D.localData.index n) k))
      atTop (𝓝 0) := by
  have hv : ∀ᶠ n : ℕ in atTop, |-D.bankHeight n| ≤ D.bankHeight n :=
    Eventually.of_forall (fun n => by rw [abs_neg, abs_of_nonneg (D.bankHeight_nonneg n)])
  have h := (D.normalized_mesoscopic_remainder_tendsto hr hA hz half heven b k).sub
    ((D.modelConnector_vanish hr hA hz b k (fun n => -D.bankHeight n) hv).const_mul
      ((2 * (Real.pi : ℂ) * Complex.I)^r))
  simp only [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [hv, D.bankMoment_deformation hr hA hz b k] with n hvn hbank
  have he : lateralRealMoment r b A z (D.localData.index n) k = D.bankMoment b k n 0 := by
    simp [lateralRealMoment, bankMoment, bankIntegrand]
  rw [he]
  linear_combination -D.realNormalizer b n * ((2 * (Real.pi : ℂ) * Complex.I)^r) *
    hbank (-D.bankHeight n) hvn

theorem normalized_mesoscopic_hankel_tendsto (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (half : ℕ) (heven : r = 2 * half) (b k : ℕ) :
    Tendsto (fun n => D.realNormalizer b n *
      asymmetricHankelIntegral (1 / 2) (-D.bankHeight n) (D.bankHeight n)
        (scaledKernel r b A z half (D.localData.index n) k)) atTop
      (𝓝 ((2 * (Real.pi : ℂ) * Complex.I)^r * (-(saddleScale r A z : ℂ))^k)) := by
  have ht := ((D.real_normalized_moment_tendsto hr hA hz b k).const_mul
    ((2 * (Real.pi : ℂ) * Complex.I)^r)).add
      (D.normalized_mesoscopic_real_remainder_tendsto hr hA hz half heven b k)
  simp only [add_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun n => by ring)

theorem powerMomentTransform_eq_mesoscopic (hr : 3 ≤ r) (hA : ∀ i, 0 < A i)
    (half : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : Fin r,
      powerMomentTransform r (D.localData.index n) (branchIntegral r 0 A z half (D.localData.index n)) k =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          asymmetricHankelIntegral (1 / 2) (-D.bankHeight n) (D.bankHeight n)
            (scaledKernel r 0 A z half (D.localData.index n) k.val) := by
  filter_upwards [D.localData.index_tendsto.eventually (branchIntegral_eq_mesoscopic (by omega : 1 < r) hA 0 z half)]
    with n hn k
  have he : asymmetricHankelIntegral (1 / 2) (-D.bankHeight n) (D.bankHeight n)
      (scaledKernel r 0 A z half (D.localData.index n) k.val) =
        ((-(largeScale r (D.localData.index n) : ℂ))^k.val)⁻¹ *
          asymmetricHankelIntegral (1 / 2) (-D.bankHeight n) (D.bankHeight n)
            (fun x => (-x)^k.val * kernel r 0 A z half (D.localData.index n) x) := by
    have hf : scaledKernel r 0 A z half (D.localData.index n) k.val =
        fun x => ((-(largeScale r (D.localData.index n) : ℂ))^k.val)⁻¹ *
          ((-x)^k.val * kernel r 0 A z half (D.localData.index n) x) :=
      funext (fun x => scaledKernel_eq_weighted 0 z half (D.localData.index n) k.val x)
    rw [hf, asymmetricHankelIntegral_const_mul]
  change ((-(largeScale r (D.localData.index n) : ℂ))^k.val)⁻¹ * branchIntegral r 0 A z half (D.localData.index n) k = _
  rw [hn k, he]
  simp only [Nat.cast_zero, zero_mul, zero_sub]
  dsimp only [bankHeight]
  ring

noncomputable def localNormalizer (n : ℕ) : ℂ :=
  D.localData.normalizer ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    (2 * (Real.pi : ℂ) * Complex.I)^r) (D.saddleKernel 0) n

noncomputable def normalizingScalar (n : ℕ) : ℂ := D.localNormalizer (n - D.localData.offset)

theorem local_normalized_originalMoment_tendsto (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (half : ℕ) (heven : r = 2 * half) (k : Fin r) :
    Tendsto (fun n => D.localNormalizer n *
      powerMomentTransform r (D.localData.index n) (branchIntegral r 0 A z half (D.localData.index n)) k) atTop
      (𝓝 ((-(saddleScale r A z : ℂ))^k.val)) := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have ht := (D.normalized_mesoscopic_hankel_tendsto hr hA hz half heven 0 k.val).const_mul ((c^r)⁻¹)
  have hcanc : (c^r)⁻¹ * (c^r * (-(saddleScale r A z : ℂ))^k.val) = (-(saddleScale r A z : ℂ))^k.val := by
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc), one_mul]
  rw [hcanc] at ht
  apply ht.congr'
  filter_upwards [D.powerMomentTransform_eq_mesoscopic hr hA half] with n hn
  rw [hn k]
  dsimp only [localNormalizer, realNormalizer, CompactSaddleFamily.LocalParabolicData.gaussianFactor, CompactSaddleFamily.LocalParabolicData.index,
    CompactSaddleFamily.LocalParabolicData.normalizer]
  change (c^r)⁻¹ * ((D.localData.gaussianFactor n / (1 * (largeScale r (D.localData.index n) : ℂ) * D.saddleKernel 0 n)) * _) =
    (D.localData.gaussianFactor n / ((c⁻¹ * c^r) * (largeScale r (D.localData.index n) : ℂ) * D.saddleKernel 0 n)) * (c⁻¹ * _)
  field_simp

theorem normalized_originalMoment_tendsto (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (half : ℕ) (heven : r = 2 * half) (k : Fin r) :
    Tendsto (fun n => D.normalizingScalar n * powerMomentTransform r n (branchIntegral r 0 A z half n) k)
      atTop (𝓝 ((-(saddleScale r A z : ℂ))^k.val)) := by
  exact D.localData.tendsto_deindex (f := fun m n => D.localNormalizer n *
    powerMomentTransform r m (branchIntegral r 0 A z half m) k)
    (D.local_normalized_originalMoment_tendsto hr hA hz half heven k)

end LateralLocalData
end ThisWork
