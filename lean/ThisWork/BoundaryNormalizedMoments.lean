module

public import ThisWork.BoundaryMomentConcentration
public import ThisWork.OriginalMomentLimits

/-! Normalized moments of the complete auxiliary boundary contour. -/

@[expose] public section
namespace ThisWork

open Set Filter MeasureTheory
open scoped Topology

theorem FixedPolynomialBound.norm_div_reflected_tendsto {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z L : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (half : ℕ) (hrh : r = 2 * half) (hL : L < 1) {f : ℕ → ℂ}
    (hf : FixedPolynomialBound (commonScale r 0 A z) f) :
    Tendsto (fun n => ‖f n‖ / reflectedRealIntegral r 0 A z n L) atTop (𝓝 0) := by
  obtain ⟨C, _, hlo⟩ := reflectedRealIntegral_lower hr hA hz half hrh hL 0
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < reflectedRealIntegral r 0 A z n L :=
    hlo.mono (fun n hn => (mul_pos (commonScale_pos hA hz 0 n) (Real.exp_pos _)).trans_le hn)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le (div_nonneg (norm_nonneg _)
      (integral_nonneg (fun _ => norm_nonneg _))))
  · intro ε hε
    filter_upwards [hf.eventually_le_reflectedRealIntegral hr hA hz half hrh hL 0
      (half_pos hε), hpos] with n hn hn0
    exact lt_of_le_of_lt ((div_le_iff₀ hn0).mpr hn) (half_lt_self hε)

theorem boundary_bank_residual_eq {r : ℕ} (hr : 0 < r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (half : ℕ) (hrh : r = 2 * half)
    (z : ℝ) (n k : ℕ) {L y : ℝ} (hL : L < 1) (hy : |y| = 1) (ζ : ℂ) :
    (∫ u in Iic L, (normalizedBankPoint r n y u ^ k - ζ) *
      boundaryKernel r 0 A z n ((u : ℂ) + (y : ℂ) * Complex.I)) =
      ((-(largeScale r n : ℂ)) ^ k)⁻¹ *
        (∫ u in Iic L, (-((u : ℂ) + (y : ℂ) * Complex.I)) ^ k *
          boundaryKernel r 0 A z n ((u : ℂ) + (y : ℂ) * Complex.I)) -
      ζ * (∫ u in Iic L, boundaryKernel r 0 A z n ((u : ℂ) + (y : ℂ) * Complex.I)) := by
  have hp := integrableOn_weighted_boundary_horizontal hr hA half hrh 0 z n k hL hy
  have h0 := integrableOn_weighted_boundary_horizontal hr hA half hrh 0 z n 0 hL hy
  simp only [Nat.cast_zero, zero_mul, zero_sub] at hp h0
  simp only [pow_zero, one_mul] at h0
  have he (u : ℝ) : (normalizedBankPoint r n y u ^ k - ζ) *
      boundaryKernel r 0 A z n ((u : ℂ) + (y : ℂ) * Complex.I) =
      ((-(largeScale r n : ℂ)) ^ k)⁻¹ *
        ((-((u : ℂ) + (y : ℂ) * Complex.I)) ^ k *
          boundaryKernel r 0 A z n ((u : ℂ) + (y : ℂ) * Complex.I)) -
      ζ * boundaryKernel r 0 A z n ((u : ℂ) + (y : ℂ) * Complex.I) := by
    rw [normalizedBankPoint_pow_eq]
    ring
  simp_rw [he]
  rw [integral_sub (hp.const_mul _) (h0.const_mul _), integral_const_mul, integral_const_mul]

theorem boundary_hankel_residual_split {r : ℕ} (hr : 0 < r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (half : ℕ) (hrh : r = 2 * half)
    (z : ℝ) (n k : ℕ) {L : ℝ} (hL : L < 1) (ζ : ℂ) :
    ((-(largeScale r n : ℂ)) ^ k)⁻¹ *
        hankelIntegral (1 / 2) 1 (fun x => (-x) ^ k * boundaryKernel r 0 A z n x) -
      ζ * hankelIntegral (1 / 2) 1 (boundaryKernel r 0 A z n) =
      (∫ u in Iic L, (normalizedBankPoint r n (-1) u ^ k - ζ) *
        boundaryKernel r 0 A z n ((u : ℂ) - Complex.I)) -
      (∫ u in Iic L, (normalizedBankPoint r n 1 u ^ k - ζ) *
        boundaryKernel r 0 A z n ((u : ℂ) + Complex.I)) +
      (((-(largeScale r n : ℂ)) ^ k)⁻¹ * boundaryFiniteMoment r A z n k L -
        ζ * boundaryFiniteMoment r A z n 0 L) := by
  have h0 := weighted_boundary_hankel_split hr hA half hrh z n 0 hL
  simp only [pow_zero, one_mul] at h0
  have hm := boundary_bank_residual_eq hr hA half hrh z n k hL (y := -1) (by norm_num) ζ
  have hp := boundary_bank_residual_eq hr hA half hrh z n k hL (y := 1) (by norm_num) ζ
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, ← sub_eq_add_neg] at hm hp
  rw [hm, hp, weighted_boundary_hankel_split hr hA half hrh z n k hL, h0]
  ring

theorem boundary_hankel_power_residual_tendsto {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (half : ℕ) (hrh : r = 2 * half) (k : ℕ) :
    Tendsto (fun n => ‖((-(largeScale r n : ℂ)) ^ k)⁻¹ *
      hankelIntegral (1 / 2) 1 (fun x => (-x) ^ k * boundaryKernel r 0 A z n x) -
        (-(saddleScale r A z : ℂ)) ^ k * hankelIntegral (1 / 2) 1 (boundaryKernel r 0 A z n)‖ /
          reflectedRealIntegral r 0 A z n (-(6 * (r : ℝ)))) atTop (𝓝 0) := by
  let L := -(6 * (r : ℝ))
  let ζ := (-(saddleScale r A z : ℂ)) ^ k
  let lo (n : ℕ) := ∫ u in Iic L, (normalizedBankPoint r n (-1) u ^ k - ζ) *
    boundaryKernel r 0 A z n ((u : ℂ) - Complex.I)
  let hi (n : ℕ) := ∫ u in Iic L, (normalizedBankPoint r n 1 u ^ k - ζ) *
    boundaryKernel r 0 A z n ((u : ℂ) + Complex.I)
  let J (n : ℕ) := reflectedRealIntegral r 0 A z n L
  have hL : L ≤ 1 / 2 := by dsimp only [L]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hL1 : L < 1 := lt_of_le_of_lt hL (by norm_num)
  have hlo := boundary_bank_power_residual_tendsto hr hA hz half hrh k (y := -1) (Or.inr rfl)
  have hhi := boundary_bank_power_residual_tendsto hr hA hz half hrh k (y := 1) (Or.inl rfl)
  have hfk := (boundaryFiniteMoment_polynomial_bound (by omega : 0 < r) hA hz k hL).norm_div_reflected_tendsto
    hr hA hz half hrh hL1
  have hf0 := (boundaryFiniteMoment_polynomial_bound (by omega : 0 < r) hA hz 0 hL).norm_div_reflected_tendsto
    hr hA hz half hrh hL1
  have hlim : Tendsto (fun n => ‖lo n‖ / J n + ‖hi n‖ / J n +
      ‖boundaryFiniteMoment r A z n k L‖ / J n +
        ‖ζ‖ * (‖boundaryFiniteMoment r A z n 0 L‖ / J n)) atTop (𝓝 0) := by
    simpa only [lo, hi, J, L, ζ, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul,
      ← sub_eq_add_neg, add_zero, mul_zero] using ((hlo.add hhi).add hfk).add (hf0.const_mul ‖ζ‖)
  apply squeeze_zero' (Eventually.of_forall (fun n => div_nonneg (norm_nonneg _)
    (integral_nonneg (fun _ => norm_nonneg _)))) _ hlim
  filter_upwards [(largeScale_tendsto (by omega : 1 < r)).eventually (eventually_ge_atTop (1 : ℝ))]
    with n hn
  let D := ((-(largeScale r n : ℂ)) ^ k)⁻¹
  have hD : ‖D‖ ≤ 1 := by
    dsimp only [D]
    rw [norm_inv, norm_pow, norm_neg, Complex.norm_of_nonneg (by linarith : 0 ≤ largeScale r n)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hn)
  have hfinite : ‖D * boundaryFiniteMoment r A z n k L - ζ * boundaryFiniteMoment r A z n 0 L‖ ≤
      ‖boundaryFiniteMoment r A z n k L‖ + ‖ζ‖ * ‖boundaryFiniteMoment r A z n 0 L‖ := by
    have h := norm_sub_le (D * boundaryFiniteMoment r A z n k L) (ζ * boundaryFiniteMoment r A z n 0 L)
    rw [norm_mul, norm_mul] at h
    nlinarith [mul_le_mul_of_nonneg_right hD (norm_nonneg (boundaryFiniteMoment r A z n k L))]
  have hb : ‖D * hankelIntegral (1 / 2) 1 (fun x => (-x) ^ k * boundaryKernel r 0 A z n x) -
      ζ * hankelIntegral (1 / 2) 1 (boundaryKernel r 0 A z n)‖ ≤
        ‖lo n‖ + ‖hi n‖ + ‖boundaryFiniteMoment r A z n k L‖ +
          ‖ζ‖ * ‖boundaryFiniteMoment r A z n 0 L‖ := by
    rw [boundary_hankel_residual_split (by omega : 0 < r) hA half hrh z n k hL1 ζ]
    have h := norm_add_le (lo n - hi n)
      (D * boundaryFiniteMoment r A z n k L - ζ * boundaryFiniteMoment r A z n 0 L)
    have hs := norm_sub_le (lo n) (hi n)
    change ‖lo n - hi n + (D * boundaryFiniteMoment r A z n k L -
      ζ * boundaryFiniteMoment r A z n 0 L)‖ ≤ _
    linarith
  have hJ : 0 ≤ J n := integral_nonneg (fun _ => norm_nonneg _)
  exact (div_le_div_of_nonneg_right hb hJ).trans_eq (by ring)

theorem boundary_normalized_powerMoment_tendsto {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (half : ℕ) (hrh : r = 2 * half) (k : Fin r) :
    Tendsto (fun n => powerMomentTransform r n (boundaryIntegral r 0 A z n) k /
      boundaryIntegral r 0 A z n ⟨0, by omega⟩) atTop
        (𝓝 ((-(saddleScale r A z : ℂ)) ^ k.val)) := by
  let H (n : ℕ) := hankelIntegral (1 / 2) 1 (boundaryKernel r 0 A z n)
  let Hk (n : ℕ) := hankelIntegral (1 / 2) 1
    (fun x => (-x) ^ k.val * boundaryKernel r 0 A z n x)
  let D (n : ℕ) := ((-(largeScale r n : ℂ)) ^ k.val)⁻¹
  let ζ := (-(saddleScale r A z : ℂ)) ^ k.val
  let J (n : ℕ) := reflectedRealIntegral r 0 A z n (-(6 * (r : ℝ)))
  let C : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hC : C ≠ 0 := inv_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have h0 (n : ℕ) : boundaryIntegral r 0 A z n ⟨0, by omega⟩ = C * H n := by
    simp only [boundaryIntegral, pow_zero, one_mul]
    rfl
  have hk (n : ℕ) : powerMomentTransform r n (boundaryIntegral r 0 A z n) k = C * (D n * Hk n) := by
    simp only [powerMomentTransform, LinearMap.coe_mk, AddHom.coe_mk, boundaryIntegral,
      Nat.cast_zero, zero_mul, zero_sub]
    dsimp only [D, Hk, C]
    ring
  have hlim : Tendsto (fun n => (1 / Real.pi) * (‖D n * Hk n - ζ * H n‖ / J n))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (boundary_hankel_power_residual_tendsto hr hA hz half hrh k.val).const_mul (1 / Real.pi)
  obtain ⟨_, _, hlo⟩ := reflectedRealIntegral_lower hr hA hz half hrh
    (show -(6 * (r : ℝ)) < 1 by nlinarith [Nat.cast_nonneg (α := ℝ) r]) 0
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [hlo, boundary_hankel_comparable_real hr hA hz half hrh 0] with n hnL hnC
  have hJ : 0 < J n := (mul_pos (commonScale_pos hA hz 0 n) (Real.exp_pos _)).trans_le hnL
  have hπJ : 0 < Real.pi * J n := mul_pos Real.pi_pos hJ
  have hH : H n ≠ 0 := norm_pos_iff.mp (hπJ.trans_le hnC.1)
  have he : powerMomentTransform r n (boundaryIntegral r 0 A z n) k /
      boundaryIntegral r 0 A z n ⟨0, by omega⟩ - ζ = (D n * Hk n - ζ * H n) / H n := by
    rw [hk, h0]
    field_simp
  change ‖_ - ζ‖ ≤ _
  rw [he, norm_div]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) hπJ hnC.1).trans_eq (by ring)

end ThisWork
