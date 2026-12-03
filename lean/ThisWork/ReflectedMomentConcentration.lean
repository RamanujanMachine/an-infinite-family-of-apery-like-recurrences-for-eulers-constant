module

public import ThisWork.ReflectedTilts
public import ThisWork.PolynomialTiltTests

/-! Moment concentration of the positive reflected integral at `-c_z`.
The proof uses scalar growth at neighboring positive values of `z`. -/

@[expose] public section
namespace ThisWork

open Set Filter MeasureTheory
open scoped Topology

noncomputable def normalizedBankPoint (r n : ℕ) (y u : ℝ) : ℂ :=
  ((u : ℂ) + (y : ℂ) * Complex.I) / (largeScale r n : ℂ)

theorem normalizedBankPoint_eq (r n : ℕ) (y u : ℝ) :
    normalizedBankPoint r n y u =
      -(((-u / largeScale r n : ℝ) : ℂ)) + ((y / largeScale r n : ℝ) : ℂ) * Complex.I := by
  unfold normalizedBankPoint
  push_cast
  ring

theorem normalizedBankPoint_pow_eq (r n : ℕ) (y u : ℝ) (k : ℕ) :
    normalizedBankPoint r n y u ^ k = ((-(largeScale r n : ℂ)) ^ k)⁻¹ *
      (-((u : ℂ) + (y : ℂ) * Complex.I)) ^ k := by
  unfold normalizedBankPoint
  rw [← div_eq_inv_mul, ← div_pow, neg_div_neg_eq]

theorem reflected_bank_power_error_tendsto {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z L : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (half : ℕ) (hrh : r = 2 * half) (hL : L ≤ 0) (k : ℕ) {y : ℝ} (hy : |y| ≤ 1) :
    (∀ᶠ n : ℕ in atTop, IntegrableOn (fun u : ℝ =>
      ‖normalizedBankPoint r n y u ^ k - (-(saddleScale r A z : ℂ)) ^ k‖ *
        ‖reflectedKernel r 0 A z n (u : ℂ)‖) (Iic L)) ∧
    Tendsto (fun n =>
      (∫ u in Iic L, ‖normalizedBankPoint r n y u ^ k -
        (-(saddleScale r A z : ℂ)) ^ k‖ * ‖reflectedKernel r 0 A z n (u : ℂ)‖) /
          reflectedRealIntegral r 0 A z n L) atTop (𝓝 0) := by
  let c := saddleScale r A z
  have hc : 0 < c := saddleScale_pos hA hz
  let W (t : ℝ) (n : ℕ) (u : ℝ) := ‖reflectedKernel r 0 A (z * Real.exp t) n (u : ℂ)‖
  let X (n : ℕ) (u : ℝ) := -u / largeScale r n
  let P (t : ℝ) := (r : ℝ) * c * Real.exp (t / r)
  let g (n : ℕ) (u : ℝ) := normalizedBankPoint r n y u ^ k - (-(c : ℂ)) ^ k
  have hP : HasDerivAt P c 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).div_const (r : ℝ)).exp).const_mul ((r : ℝ) * c)
    have hd : (r : ℝ) * c * (Real.exp (id 0 / (r : ℝ)) * (1 / r)) = c := by
      simp only [id_eq, zero_div, Real.exp_zero, one_mul]
      field_simp [Nat.cast_ne_zero.mpr (show r ≠ 0 by omega)]
    convert h using 1
    · rfl
    · exact hd.symm
  have hW (t : ℝ) (n : ℕ) : IntegrableOn (W t n) (Iic L) := by
    change Integrable (fun u : ℝ => ‖reflectedKernel r 0 A (z * Real.exp t) n (u : ℂ)‖)
      (volume.restrict (Iic L))
    simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
      (integrableOn_reflectedKernel_horizontal (by omega : 0 < r) hA half hrh 0 (z * Real.exp t)
        n (by linarith : L < 1) (y := 0) (by norm_num)).norm
  have htilt (t : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ᵐ u ∂volume.restrict (Iic L),
      W t n u = Real.exp (t * largeScale r n * X n u) * W 0 n u := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply Eventually.of_forall
    intro u
    have hR : largeScale r n ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
    dsimp only [W, X]
    rw [reflectedKernel_tilt r A hz, norm_mul, Complex.norm_exp]
    simp only [Real.exp_zero, mul_one, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, neg_zero, mul_zero, sub_zero]
    congr 2
    field_simp
  have hG (t : ℝ) : HasLogNormGrowth r (gammaScale r A) (P t)
      (fun n => ∫ u in Iic L, W t n u) := by
    change HasLogNormGrowth r (gammaScale r A)
      ((r : ℝ) * saddleScale r A z * Real.exp (t / r))
      (fun n => reflectedRealIntegral r 0 A (z * Real.exp t) n L)
    simpa only [saddleScale_mul_exp hA hz, mul_assoc] using
      reflectedRealIntegral_hasLogNormGrowth hr hA (mul_pos hz (Real.exp_pos t)) half hrh (by linarith : L < 1)
  have hg (n : ℕ) : AEStronglyMeasurable (g n) (volume.restrict (Iic L)) := by
    apply Continuous.aestronglyMeasurable
    dsimp only [g, normalizedBankPoint]
    fun_prop
  have hlocal : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n : ℕ in atTop,
      ∀ᵐ u ∂volume.restrict (Iic L), |X n u - c| < δ → ‖g n u‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := Analytic.bank_power_locally_small (c := c) k hε
    have ht : Tendsto (fun n => |y| / largeScale r n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (largeScale_tendsto (by omega : 1 < r))
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [ht.eventually_lt_const hδ, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    apply Eventually.of_forall
    intro u hu
    simpa only [g, normalizedBankPoint_eq, X] using
      hb (R := largeScale r n) (t := X n u) (y := y)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn0) _) hn hu
  have henv : ∀ a > 0, ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      ∀ᵐ u ∂volume.restrict (Iic L), ‖g n u‖ ≤ K * Real.exp (a * |X n u - c|) := by
    intro a ha
    obtain ⟨K, hK, hb⟩ := Analytic.complex_power_exp_bound hc.le ha k
    refine ⟨K, hK, ?_⟩
    filter_upwards [(largeScale_tendsto (by omega : 1 < r)).eventually (eventually_ge_atTop (1 : ℝ))]
      with n hn
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    have hR : 0 < largeScale r n := zero_lt_one.trans_le hn
    have hx : 0 ≤ X n u := div_nonneg (neg_nonneg.mpr ((show u ≤ L from hu).trans hL)) hR.le
    apply hb (X n u) hx
    rw [normalizedBankPoint_eq]
    have hh := norm_add_le (-((X n u : ℝ) : ℂ)) (((y / largeScale r n : ℝ) : ℂ) * Complex.I)
    simp only [norm_neg, Complex.norm_of_nonneg hx, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one, abs_div, abs_of_pos hR] at hh
    have hyR : |y| / largeScale r n ≤ 1 := (div_le_one hR).mpr (hy.trans hn)
    exact hh.trans (by linarith)
  have h := Analytic.integral_test_tendsto_of_tilt_growth hr hP W X hW
    (fun _ _ => Eventually.of_forall (fun _ => norm_nonneg _)) htilt hG g hg hlocal henv
  simpa only [IntegrableOn, g, W, c, Real.exp_zero, mul_one, reflectedRealIntegral] using h

end ThisWork
