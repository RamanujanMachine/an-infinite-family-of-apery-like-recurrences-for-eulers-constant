module

public import ThisWork.LateralBankComparison
public import ThisWork.LateralBankGeometry
public import ThisWork.LateralMassBounds
public import ThisWork.LateralExponentialErrors
public import ThisWork.WindowIntegralComparison

/-! Absolute mass of a regular model on a displaced bank. The sharp
comparison near the saddle and the global exponential gap are both used. -/

@[expose] public section
namespace ThisWork.LateralLocalData

open Set Filter Metric MeasureTheory
open scoped Topology

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

noncomputable def bankHeight (n : ℕ) : ℝ := mesoscopicHeight r (D.localData.index n)

theorem bankHeight_nonneg (n : ℕ) : 0 ≤ D.bankHeight n :=
  Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _

noncomputable def bankCost (n : ℕ) : ℝ :=
  (2 * (r : ℝ) - 1) * (|D.bankHeight n| ^ 2 + 2 * |D.bankHeight n|)

noncomputable def bankIntegrand (b k n : ℕ) (v u : ℝ) : ℂ :=
  (((u : ℂ) + (v : ℂ) * Complex.I) / (largeScale r (D.localData.index n) : ℂ)) ^ k *
    signedKernel (-1) r b A z 0 (D.localData.index n) ((u : ℂ) + (v : ℂ) * Complex.I)

noncomputable def bankMoment (b k n : ℕ) (v : ℝ) : ℂ :=
  ∫ u in Iic (-1 : ℝ), D.bankIntegrand b k n v u

noncomputable def bankMass (b k n : ℕ) (v : ℝ) : ℝ :=
  ∫ u in Iic (-1 : ℝ), ‖D.bankIntegrand b k n v u‖

theorem bankCost_scaled_tendsto (hr : 1 < r) :
    Tendsto (fun n => D.bankCost n / largeScale r (D.localData.index n)) atTop (𝓝 0) := by
  have ht := ((mesoscopicHeight_vertical_cost hr).comp D.localData.index_tendsto).const_mul (2 * (r : ℝ) - 1)
  simp only [mul_zero] at ht
  convert ht using 1
  ext n
  dsimp only [bankCost, bankHeight, Function.comp_def]
  ring

theorem bankIntegrand_continuous (hA : ∀ i, 0 < A i) (b k n : ℕ) (v : ℝ) :
    ContinuousOn (D.bankIntegrand b k n v) (Iic (-1 : ℝ)) := by
  intro u hu
  have hx : ((u : ℂ) + (v : ℂ) * Complex.I).re < 1 := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
    have hu' : u ≤ -1 := hu
    linarith
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.mul (by fun_prop)
  exact ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + (v : ℂ) * Complex.I)
    (differentiableAt_lateralKernel hA b z (D.localData.index n) hx).continuousAt (by fun_prop)

theorem bankIntegrand_integrable (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ v : ℝ, |v| ≤ D.bankHeight n →
      IntegrableOn (D.bankIntegrand b k n v) (Iic (-1 : ℝ)) := by
  obtain ⟨g₀, hg₀, C₀, hC₀, hi₀⟩ := D.real_moment_remainder hr hA hz b 0
  obtain ⟨g, hg, C, hC, hi⟩ := D.real_moment_remainder hr hA hz b k
  have hv := ((mesoscopicHeight_scaled_ratio (by omega : 1 < r)).comp D.localData.index_tendsto).eventually_lt_const
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hi₀, hi, hv, D.realWindow_geometry (by omega : 1 < r)] with n hn₀ hn hvn hgeo
  intro v hv
  have hR := hgeo.1
  have hvR : |v| ≤ largeScale r (D.localData.index n) :=
    hv.trans ((div_le_one hR).mp hvn.le)
  have hp : IntegrableOn (fun u : ℝ => ‖signedKernel (-1) r b A z 0 (D.localData.index n) u‖) (Iic (-1 : ℝ)) := by
    have hi₀' : IntegrableOn (fun u : ℝ => ‖((u : ℂ) / (largeScale r (D.localData.index n) : ℂ)) ^ 0 * signedKernel (-1) r b A z 0 (D.localData.index n) u‖) (Iic (1 / 2 : ℝ)) := hn₀.1.norm
    simp only [pow_zero, one_mul] at hi₀'
    exact hi₀'.mono_set (by intro u hu; change u ≤ -1 at hu; change u ≤ 1 / 2; linarith)
  have hqU : IntegrableOn (fun u : ℝ => ‖((u : ℂ) / (largeScale r (D.localData.index n) : ℂ)) ^ k * signedKernel (-1) r b A z 0 (D.localData.index n) u‖) (Iic (1 / 2 : ℝ)) := hn.1.norm
  have hq := hqU.mono_set (show Iic (-1 : ℝ) ⊆ Iic (1 / 2 : ℝ) from
    fun u hu => le_trans hu (by norm_num))
  apply ((hp.add hq).const_mul ((2 : ℝ)^k * Real.exp (D.bankCost n))).mono'
    ((D.bankIntegrand_continuous hA b k n v).aestronglyMeasurable measurableSet_Iic)
  apply (ae_restrict_mem measurableSet_Iic).mono
  intro u hu
  exact norm_lateral_bank_power_le (by omega) hA b z (D.localData.index n) k hR hu
    (hv.trans (le_abs_self _)) hvR

theorem uniform_normalized_bank_mass_bound (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) :
    ∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ v : ℝ, |v| ≤ D.bankHeight n →
      ‖D.realNormalizer b n‖ * D.bankMass b k n v ≤ B := by
  obtain ⟨κ, hκ, hgeo⟩ := D.realWindow_bank_geometry (by omega) hA hz
  obtain ⟨g₀, hg₀, C₀, hC₀, hi₀⟩ := D.real_moment_remainder hr hA hz b 0
  obtain ⟨g, hg, C, hC, hi⟩ := D.real_moment_remainder hr hA hz b k
  have hnear := D.localData.index_tendsto.eventually (eventually_lateralKernel_mesoscopic_near
    (by omega : 1 < r) hA b z hκ)
  have hvR := ((mesoscopicHeight_scaled_ratio (by omega : 1 < r)).comp D.localData.index_tendsto).eventually_lt_const
    (show (0 : ℝ) < 1 by norm_num)
  have hfar₀ := (D.normalized_outside_real_mass_vanish hr hA hz b 0 D.bankCost
    (D.bankCost_scaled_tendsto (by omega))).eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  have hfar := (D.normalized_outside_real_mass_vanish hr hA hz b k D.bankCost
    (D.bankCost_scaled_tendsto (by omega))).eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  let L : ℝ := 2 ^ (k + 1) * (1 + (saddleScale r A z + 1) ^ k)
  have hL : 0 ≤ L := by dsimp only [L]; positivity [saddleScale_pos hA hz]
  refine ⟨2 * L + 2 * 2 ^ k, by positivity, ?_⟩
  filter_upwards [hgeo, hnear, hvR, hfar₀, hfar, hi₀, hi,
    D.bankIntegrand_integrable hr hA hz b k, D.normalized_real_mass_bound hr hA hz b,
    D.realWindow_geometry (by omega : 1 < r)] with n hngeo hnnear hnR hnfar₀ hnfar hn₀ hn hni hmass hgeoR
  intro v hv
  let R := largeScale r (D.localData.index n)
  let W := Ioc (R * ((D.localData.center n).re - D.localData.realWindowLeft))
    (R * ((D.localData.center n).re + D.localData.realWindowRight))
  let p : ℝ → ℝ := fun u => ‖signedKernel (-1) r b A z 0 (D.localData.index n) u‖
  let q : ℝ → ℝ := fun u => ‖((u : ℂ) / (R : ℂ)) ^ k * signedKernel (-1) r b A z 0 (D.localData.index n) u‖
  have hR : 0 < R := hgeoR.1
  have hvR' : |v| ≤ R := hv.trans ((div_le_one hR).mp hnR.le)
  have hp : IntegrableOn p (Iic (1 / 2 : ℝ)) := by
    change IntegrableOn (fun u : ℝ => ‖signedKernel (-1) r b A z 0 (D.localData.index n) u‖) (Iic (1 / 2 : ℝ))
    have hh : IntegrableOn (fun u : ℝ => ‖((u : ℂ) / (largeScale r (D.localData.index n) : ℂ)) ^ 0 * signedKernel (-1) r b A z 0 (D.localData.index n) u‖) (Iic (1 / 2 : ℝ)) := hn₀.1.norm
    simpa only [pow_zero, one_mul] using hh
  have hq : IntegrableOn q (Iic (1 / 2 : ℝ)) := hn.1.norm
  have hWS : W ⊆ Iic (-1 : ℝ) := fun u hu => hu.2.trans hngeo.2.1
  have hSU : Iic (-1 : ℝ) ⊆ Iic (1 / 2 : ℝ) := fun u hu => hu.trans (by norm_num)
  have hnearB : ∀ u ∈ W, ‖D.bankIntegrand b k n v u‖ ≤ L * p u := by
    intro u hu
    have huκ := hu.2.trans hngeo.1
    have hF := hnnear u v huκ hv
    have hpw := Analytic.norm_shifted_scaled_pow_le (u := u) hR hvR' k
    have huR := hngeo.2.2 u hu
    have hc : 0 ≤ saddleScale r A z + 1 := by positivity [saddleScale_pos hA hz]
    have hpw' : ‖((u : ℂ) + (v : ℂ) * Complex.I) / (R : ℂ)‖ ^ k ≤
        2 ^ k * (1 + (saddleScale r A z + 1) ^ k) :=
      hpw.trans (mul_le_mul_of_nonneg_left (add_le_add_right
        (pow_le_pow_left₀ (norm_nonneg _) huR k) 1) (by positivity))
    change ‖_ * _‖ ≤ _
    rw [norm_mul, norm_pow]
    apply (mul_le_mul hpw' hF (norm_nonneg _) (by positivity)).trans_eq
    dsimp only [L, p]
    rw [pow_succ]
    ring
  have hfarB : ∀ u ∈ Iic (-1 : ℝ) \ W, ‖D.bankIntegrand b k n v u‖ ≤
      (2 : ℝ) ^ k * Real.exp (D.bankCost n) * (p u + q u) := by
    intro u hu
    exact norm_lateral_bank_power_le (by omega) hA b z (D.localData.index n) k hR hu.1
      (hv.trans (le_abs_self _)) hvR'
  have hb := Analytic.integral_window_comparison measurableSet_Iic measurableSet_Ioc hWS hSU
    (hni v hv).norm hp hq (fun u => norm_nonneg _) (fun u => norm_nonneg _) hL
    (show 0 ≤ (2 : ℝ)^k * Real.exp (D.bankCost n) by positivity) hnearB hfarB
  change D.bankMass b k n v ≤ L * (∫ u in Iic (1 / 2 : ℝ), p u) +
    (2 : ℝ)^k * Real.exp (D.bankCost n) *
      ((∫ u in Iic (1 / 2 : ℝ), Wᶜ.indicator p u) + ∫ u in Iic (1 / 2 : ℝ), Wᶜ.indicator q u) at hb
  have h₀ : (∫ u in Iic (1 / 2 : ℝ), Wᶜ.indicator p u) = D.outsideRealMomentNorm b 0 n := by
    simp only [outsideRealMomentNorm, pow_zero, one_mul]; rfl
  have hk : (∫ u in Iic (1 / 2 : ℝ), Wᶜ.indicator q u) = D.outsideRealMomentNorm b k n := rfl
  rw [h₀, hk] at hb
  have hb' := mul_le_mul_of_nonneg_left hb (norm_nonneg (D.realNormalizer b n))
  calc
    _ ≤ L * (‖D.realNormalizer b n‖ * (∫ u in Iic (1 / 2 : ℝ), p u)) +
        (2 : ℝ)^k * ((‖D.realNormalizer b n‖ * Real.exp (D.bankCost n) * D.outsideRealMomentNorm b 0 n) +
          (‖D.realNormalizer b n‖ * Real.exp (D.bankCost n) * D.outsideRealMomentNorm b k n)) :=
      hb'.trans_eq (by ring)
    _ ≤ L * 2 + (2 : ℝ)^k * (1 + 1) :=
      add_le_add (mul_le_mul_of_nonneg_left hmass hL)
        (mul_le_mul_of_nonneg_left (add_le_add hnfar₀.le hnfar.le) (by positivity))
    _ = _ := by ring

end ThisWork.LateralLocalData
