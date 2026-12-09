module

public import ThisWork.LocalModelMoments

/-! Bookkeeping and Gaussian normalization of a regular saddle model.
These constructions do not depend on the Gamma representation or contour. -/

@[expose] public section
namespace ThisWork.CompactSaddleFamily.LocalParabolicData

open Set Filter Metric
open scoped Topology OnePoint

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} {j : ℤ} {ζ : ℂ} {δ : ℝ}
    {equation : ℕ → ℂ → OnePoint ℕ → ℂ}
    {S : CompactSaddleFamily r A z j ζ δ equation} {v curvature : ℂ} (D : S.LocalParabolicData v curvature)

def offset : ℕ := D.shift + S.firstIndex

def index (n : ℕ) : ℕ := n + D.shift + S.firstIndex

noncomputable def center (n : ℕ) : ℂ := S.saddle (n + D.shift)

noncomputable def saddleKernel (F : ℕ → ℂ → ℂ) (n : ℕ) : ℂ :=
  F (D.index n) ((largeScale r (D.index n) : ℂ) * D.center n)

noncomputable def gaussianFactor (n : ℕ) : ℂ := D.quadraticRoot n *
  (((largeScale r (D.index n)) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2 : ℝ) : ℝ) : ℂ)

noncomputable def normalizer (c : ℂ) (K : ℕ → ℂ) (n : ℕ) : ℂ :=
  D.gaussianFactor n / (c * (largeScale r (D.index n) : ℂ) * K n)

theorem index_eq_add_offset (n : ℕ) : D.index n = n + D.offset := by
  simp only [index, offset, Nat.add_assoc]

theorem index_tendsto : Tendsto D.index atTop atTop :=
  (tendsto_add_atTop_nat S.firstIndex).comp (tendsto_add_atTop_nat D.shift)

theorem center_tendsto : Tendsto D.center atTop (𝓝 ζ) := by
  change Tendsto (fun n : ℕ => S.saddle (n + D.shift)) atTop (𝓝 ζ)
  simpa only [S.saddle_limit, Function.comp_def] using
    ((OnePoint.continuous_iff_from_nat S.saddle).mp S.saddle.continuous).comp
      (tendsto_add_atTop_nat D.shift)

theorem gaussianFactor_norm {n : ℕ} (hR : 0 < largeScale r (D.index n)) :
    ‖D.gaussianFactor n‖ = ‖D.quadraticRoot n‖ *
      largeScale r (D.index n) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2 : ℝ) := by
  have hG : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  rw [gaussianFactor, norm_mul, Complex.norm_of_nonneg (by positivity)]
  ring

theorem eventually_normalizer_ne_zero (hr : 1 < r) (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0)
    {K : ℕ → ℂ} (hK : ∀ᶠ n : ℕ in atTop, K n ≠ 0) :
    ∀ᶠ n : ℕ in atTop, D.normalizer c K n ≠ 0 := by
  filter_upwards [hK, ((largeScale_tendsto hr).comp D.index_tendsto).eventually
    (eventually_gt_atTop (0 : ℝ))] with n hnK hR
  have hroot : D.quadraticRoot n ≠ 0 := Neuschel.leadingRoot_ne_zero 2
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr D.speed_pos.ne') hv) _
  have hG : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  exact div_ne_zero (mul_ne_zero hroot (Complex.ofReal_ne_zero.mpr
    (div_ne_zero (Real.rpow_pos_of_pos hR _).ne' hG)))
    (mul_ne_zero (mul_ne_zero hc (Complex.ofReal_ne_zero.mpr hR.ne')) hnK)

/-- The reciprocal normalizer is the Gaussian coefficient in the original
contour parameter. The positive rescaling of that parameter cancels. -/
theorem inverse_normalizer_eq_gaussian {n : ℕ} (hR : 0 < largeScale r (D.index n))
    (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0) {K : ℕ → ℂ} (hK : K n ≠ 0) :
    (D.normalizer c K n)⁻¹ =
      c * K n * v * (Real.sqrt (Real.pi * largeScale r (D.index n)) : ℂ) /
        Neuschel.normalizedRoot 2 (S.phaseCoefficients 0 (n + D.shift : ℕ) * v ^ 2) := by
  let B := S.phaseCoefficients 0 (n + D.shift : ℕ)
  let R := largeScale r (D.index n)
  have hB : B * v^2 ≠ 0 := mul_ne_zero (S.phaseCoefficients_zero_ne _) (pow_ne_zero _ hv)
  have hs : (D.speed : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.speed_pos.ne'
  have hroot : Neuschel.normalizedRoot 2 (B * v^2) ≠ 0 := Complex.exp_ne_zero _
  have hQ : D.quadraticRoot n = Neuschel.normalizedRoot 2 (B * v^2) / v := by
    simp only [quadraticRoot, Analytic.parameterShift_nat, Neuschel.leadingRoot]
    change Neuschel.normalizedRoot 2 (B * ((D.speed : ℂ) * v)^2) / ((D.speed : ℂ) * v) = _
    rw [show B * ((D.speed : ℂ) * v)^2 = (D.speed : ℂ)^2 * (B*v^2) by ring,
      Neuschel.normalizedRoot_pos_scale (by decide) D.speed_pos hB]
    field_simp
  have hS : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hSQ : (Real.sqrt R : ℂ)^2 = (R : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hR.le]
  rw [normalizer, inv_div, gaussianFactor, hQ, Real.Gamma_one_half_eq,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, Complex.ofReal_mul, Complex.ofReal_div]
  change c * (R : ℂ) * K n /
      (Neuschel.normalizedRoot 2 (B*v^2) / v * ((Real.sqrt R : ℂ) / (Real.sqrt Real.pi : ℂ))) =
      c * K n * v * ((Real.sqrt Real.pi : ℂ) * (Real.sqrt R : ℂ)) / Neuschel.normalizedRoot 2 (B*v^2)
  rw [← hSQ]
  field_simp [Complex.ofReal_ne_zero.mpr hS.ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 Real.pi_pos).ne']

theorem normalizer_norm {n : ℕ} (hR : 0 < largeScale r (D.index n)) (c : ℂ) (K : ℕ → ℂ) :
    ‖D.normalizer c K n‖ = ‖D.quadraticRoot n‖ * largeScale r (D.index n) ^ (1 / 2 : ℝ) /
      (Real.Gamma (1 / 2 : ℝ) * ‖c‖ * largeScale r (D.index n) * ‖K n‖) := by
  rw [normalizer, norm_div, norm_mul, norm_mul, Complex.norm_of_nonneg hR.le, D.gaussianFactor_norm hR]
  ring

theorem normalizer_polynomial_bounds (hr : 1 < r) (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0)
    {K : ℕ → ℂ} (hK : ∀ᶠ n : ℕ in atTop, K n ≠ 0) :
    ∃ C > 0, ∃ E > 0, ∀ᶠ n : ℕ in atTop,
      ‖D.normalizer c K n‖ * ‖K n‖ ≤ C ∧
      ‖(D.normalizer c K n)⁻¹‖ ≤ E * (D.index n : ℝ) * ‖K n‖ := by
  obtain ⟨U, hU, hroot⟩ := D.uniform_quadraticRoot_bounds hv
  have hU0 : 0 < U := by linarith
  have hG : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  let cR : ℝ := ‖c‖
  have hcR : 0 < cR := norm_pos_iff.mpr hc
  refine ⟨U / (Real.Gamma (1 / 2 : ℝ) * cR), by positivity,
    Real.Gamma (1 / 2 : ℝ) * cR * U, by positivity, ?_⟩
  filter_upwards [hK,
    ((largeScale_tendsto hr).comp D.index_tendsto).eventually (eventually_ge_atTop (1 : ℝ)),
    D.index_tendsto.eventually (eventually_ge_atTop (1 : ℕ))] with n hK hR hn
  let R := largeScale r (D.index n)
  have hR1 : 1 ≤ R := hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hp : 1 ≤ R ^ (1 / 2 : ℝ) := Real.one_le_rpow hR1 (by norm_num)
  have hpR : R ^ (1 / 2 : ℝ) ≤ R := Real.rpow_le_self_of_one_le hR1 (by norm_num)
  have hRn : R ≤ (D.index n : ℝ) := Real.rpow_le_self_of_one_le (by exact_mod_cast hn)
    (by linarith [div_nonneg zero_le_one (Nat.cast_nonneg r : (0 : ℝ) ≤ r)] : 1 - 1 / (r : ℝ) ≤ 1)
  have hroot0 : D.quadraticRoot n ≠ 0 := Neuschel.leadingRoot_ne_zero 2
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr D.speed_pos.ne') hv) _
  have hscalar : ‖D.normalizer c K n‖ = ‖D.quadraticRoot n‖ * R ^ (1 / 2 : ℝ) /
      (Real.Gamma (1 / 2 : ℝ) * cR * R * ‖K n‖) := D.normalizer_norm hR0 c K
  have hmul : ‖D.normalizer c K n‖ * ‖K n‖ =
      ‖D.quadraticRoot n‖ * R ^ (1 / 2 : ℝ) / (Real.Gamma (1 / 2 : ℝ) * cR * R) := by
    rw [hscalar]
    field_simp [norm_ne_zero_iff.mpr hK]
  have hinv : ‖(D.normalizer c K n)⁻¹‖ = Real.Gamma (1 / 2 : ℝ) * cR * R *
      ‖(D.quadraticRoot n)⁻¹‖ * ‖K n‖ / R ^ (1 / 2 : ℝ) := by
    rw [norm_inv, hscalar, norm_inv]
    field_simp [hG.ne', hcR.ne', hR0.ne', (Real.rpow_pos_of_pos hR0 (1 / 2 : ℝ)).ne',
      norm_ne_zero_iff.mpr hK, norm_ne_zero_iff.mpr hroot0]
  constructor
  · rw [hmul]
    calc
      _ ≤ U * R / (Real.Gamma (1 / 2 : ℝ) * cR * R) := div_le_div_of_nonneg_right
        (mul_le_mul (hroot n).1 hpR (Real.rpow_nonneg hR0.le _) hU0.le) (by positivity)
      _ = _ := by field_simp [hG.ne', hcR.ne', hR0.ne']
  · rw [hinv]
    calc
      _ ≤ Real.Gamma (1 / 2 : ℝ) * cR * R * ‖(D.quadraticRoot n)⁻¹‖ * ‖K n‖ :=
        div_le_self (by positivity) hp
      _ ≤ Real.Gamma (1 / 2 : ℝ) * cR * (D.index n : ℝ) * U * ‖K n‖ := by
        gcongr
        exact (hroot n).2
      _ = _ := by ring


/-- Local Neuschel asymptotics and a relative global remainder give all
model moments. The contour enters only through its proved remainder bound. -/
theorem normalized_modelMoment_tendsto (hr : 1 < r) (hv : v ≠ 0) (k : ℕ)
    {P L K : ℕ → ℂ} (hK : ∀ᶠ n : ℕ in atTop, K n ≠ 0)
    (hlocal : ∀ᶠ n : ℕ in atTop, L n = K n * D.localMoment (largeScale r (D.index n)) k n)
    {g C : ℝ} (hg : 0 < g)
    (hrem : ∀ᶠ n : ℕ in atTop, ‖(P n - L n) / K n‖ ≤ C * Real.exp (-g * largeScale r (D.index n))) :
    Tendsto (fun n => D.gaussianFactor n * (P n / K n)) atTop (𝓝 (ζ^k)) := by
  obtain ⟨U, hU, hroot⟩ := D.uniform_quadraticRoot_bounds hv
  have hU0 : 0 ≤ U := by linarith
  have hG : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      ‖D.gaussianFactor n * (P n / K n) - D.normalizedLocalMoment (largeScale r (D.index n)) k n‖ ≤
        (U * C / Real.Gamma (1 / 2 : ℝ)) *
          (largeScale r (D.index n) ^ (1 / 2 : ℝ) * Real.exp (-g * largeScale r (D.index n))) := by
    filter_upwards [hK, hlocal, hrem, ((largeScale_tendsto hr).comp D.index_tendsto).eventually
      (eventually_gt_atTop (0 : ℝ))] with n hnK hnL hnR hR
    have he : D.gaussianFactor n * (P n / K n) - D.normalizedLocalMoment (largeScale r (D.index n)) k n =
        D.gaussianFactor n * ((P n - L n) / K n) := by
      rw [hnL]
      change D.gaussianFactor n * (P n / K n) - D.gaussianFactor n * D.localMoment _ k n = _
      field_simp [hnK]
    have hfactor : ‖D.gaussianFactor n‖ ≤ U * largeScale r (D.index n) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2 : ℝ) := by
      rw [D.gaussianFactor_norm hR]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hroot n).1
        (Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)) hG.le
    rw [he, norm_mul]
    exact (mul_le_mul hfactor hnR (norm_nonneg _) (div_nonneg
      (mul_nonneg hU0 (Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)) hG.le)).trans_eq (by ring)
  have ht : Tendsto (fun n => (U * C / Real.Gamma (1 / 2 : ℝ)) *
      (largeScale r (D.index n) ^ (1 / 2 : ℝ) * Real.exp (-g * largeScale r (D.index n)))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2 : ℝ) g hg).comp
        ((largeScale_tendsto hr).comp D.index_tendsto)).const_mul (U * C / Real.Gamma (1 / 2 : ℝ))
  simpa only [index, zero_add, sub_add_cancel] using (squeeze_zero_norm' hsmall ht).add (D.normalizedLocalMoment_tendsto hr hv k)

theorem eventually_deindex {P : ℕ → ℕ → Prop}
    (h : ∀ᶠ n : ℕ in atTop, P (D.index n) n) :
    ∀ᶠ n : ℕ in atTop, P n (n - D.offset) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨N + D.offset, fun n hn => ?_⟩
  simpa only [D.index_eq_add_offset, Nat.sub_add_cancel (show D.offset ≤ n by omega)] using
    hN (n - D.offset) (by omega)

theorem tendsto_deindex {X : Type*} [TopologicalSpace X] {f : ℕ → ℕ → X} {L : X}
    (h : Tendsto (fun n => f (D.index n) n) atTop (𝓝 L)) :
    Tendsto (fun n => f n (n - D.offset)) atTop (𝓝 L) := by
  apply (tendsto_add_atTop_iff_nat D.offset).mp
  simpa only [D.index_eq_add_offset, Nat.add_sub_cancel] using h

end ThisWork.CompactSaddleFamily.LocalParabolicData
