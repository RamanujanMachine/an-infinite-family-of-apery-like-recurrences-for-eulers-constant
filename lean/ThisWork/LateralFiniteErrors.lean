module

public import ThisWork.LateralBankDeformation
public import ThisWork.FiniteHankelBounds

/-! The finite edges of the displaced contour are negligible compared
with the saddle contribution. Every connector remains explicit. -/

@[expose] public section
namespace ThisWork.LateralLocalData

open Set Filter MeasureTheory Metric
open scoped Topology

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

noncomputable def finiteCost (C E : ℝ) (n : ℕ) : ℝ :=
  C * (1 + Real.log (D.localData.index n : ℝ)) + E * D.bankHeight n + D.bankCost n

theorem finiteCost_scaled_tendsto (hr : 3 ≤ r) (C E : ℝ) :
    Tendsto (fun n => D.finiteCost C E n / largeScale r (D.localData.index n)) atTop (𝓝 0) := by
  have ht := (((one_add_log_nat_scaled_tendsto hr).comp D.localData.index_tendsto).const_mul C).add
    ((((mesoscopicHeight_scaled_ratio (by omega : 1 < r)).comp D.localData.index_tendsto).const_mul E))
  have ht' := ht.add (D.bankCost_scaled_tendsto (by omega))
  simp only [mul_zero, add_zero] at ht'
  convert ht' using 1
  ext n
  dsimp only [finiteCost, bankHeight, Function.comp_def]
  ring

theorem normalized_finite_cost_vanish (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b : ℕ) (C E : ℝ) :
    Tendsto (fun n => ‖D.realNormalizer b n‖ * (1 + largeScale r (D.localData.index n)) *
      commonScale r b A z (D.localData.index n) * Real.exp (D.finiteCost C E n)) atTop (𝓝 0) := by
  have hg : 0 < (r : ℝ) * saddleScale r A z := mul_pos (Nat.cast_pos.mpr (by omega)) (saddleScale_pos hA hz)
  simpa only [sub_self, zero_mul, zero_add] using
    D.realNormalizer_absorbs_subleading hr hA hz b hg (D.finiteCost C E) (D.finiteCost_scaled_tendsto hr C E)

theorem finite_integral_vanish (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b : ℕ) (C E : ℝ) {B L : ℝ} (hB : 0 ≤ B) (_hL : 0 ≤ L)
    (a d : ℕ → ℝ) (f : ℕ → ℝ → ℂ)
    (hb : ∀ᶠ n : ℕ in atTop,
      (∀ t ∈ uIoc (a n) (d n), ‖f n t‖ ≤ B * commonScale r b A z (D.localData.index n) *
        Real.exp (D.finiteCost C E n)) ∧
      |d n - a n| ≤ L * (1 + largeScale r (D.localData.index n))) :
    Tendsto (fun n => D.realNormalizer b n * ∫ t in a n..d n, f n t) atTop (𝓝 0) := by
  have ht := (D.normalized_finite_cost_vanish hr hA hz b C E).const_mul (B * L)
  simp only [mul_zero] at ht
  apply squeeze_zero_norm' (a := fun n => (B * L) *
    (‖D.realNormalizer b n‖ * (1 + largeScale r (D.localData.index n)) *
      commonScale r b A z (D.localData.index n) * Real.exp (D.finiteCost C E n)))
  · filter_upwards [hb] with n hn
    have hs := (commonScale_pos hA hz b (D.localData.index n)).le
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hn.1
    rw [norm_mul]
    calc
      _ ≤ ‖D.realNormalizer b n‖ *
          ((B * commonScale r b A z (D.localData.index n) * Real.exp (D.finiteCost C E n)) * |d n - a n|) :=
        mul_le_mul_of_nonneg_left hi (norm_nonneg _)
      _ ≤ ‖D.realNormalizer b n‖ *
          ((B * commonScale r b A z (D.localData.index n) * Real.exp (D.finiteCost C E n)) *
            (L * (1 + largeScale r (D.localData.index n)))) := by gcongr; exact hn.2
      _ = _ := by ring
  · exact ht

theorem model_finite_real_bound (hr : 0 < r) (hA : ∀ i, 0 < A i) (hz : 0 < z) (b : ℕ) :
    ∃ B ≥ 0, ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc (-1 : ℝ) (1 / 2),
      ‖signedKernel (-1) r b A z 0 (D.localData.index n) u‖ ≤ B * commonScale r b A z (D.localData.index n) *
        Real.exp (C * (1 + Real.log (D.localData.index n : ℝ))) := by
  let K : Set ℂ := closedBall 0 2 ∩ {s : ℂ | s.re ≤ 1 / 2}
  have hK : IsCompact K := (isCompact_closedBall 0 2).inter_right
    (isClosed_le Complex.continuous_re continuous_const)
  obtain ⟨B, hB, C, hC, hb⟩ := uniform_lateralKernel_fixed_compact_bound hr hA hz b hK
    (fun s hs => lt_of_le_of_lt hs.2 (by norm_num))
  refine ⟨B, hB, C, hC, ?_⟩
  filter_upwards [D.localData.index_tendsto.eventually hb] with n hn u hu
  apply hn u
  constructor
  · simp only [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · exact hu.2

theorem modelConnector_vanish (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) (v : ℕ → ℝ) (hv : ∀ᶠ n : ℕ in atTop, |v n| ≤ D.bankHeight n) :
    Tendsto (fun n => D.realNormalizer b n * D.modelConnector b k n (v n)) atTop (𝓝 0) := by
  obtain ⟨B, hB, C, hC, hb⟩ := D.model_finite_real_bound (by omega : 0 < r) hA hz b
  apply D.finite_integral_vanish hr hA hz b C 0 (B := (2 : ℝ)^(k+1) * B) (L := 1)
    (by positivity) zero_le_one v (fun _ => 0)
  filter_upwards [hv, hb,
    ((largeScale_tendsto (by omega : 1 < r)).comp D.localData.index_tendsto).eventually (eventually_ge_atTop (1 : ℝ)),
    ((mesoscopicHeight_scaled_ratio (by omega : 1 < r)).comp D.localData.index_tendsto).eventually_lt_const
      (show (0 : ℝ) < 1 by norm_num)] with n hvn hn hR1 hh
  let R := largeScale r (D.localData.index n)
  have hR1' : 1 ≤ R := hR1
  have hR : 0 < R := zero_lt_one.trans_le hR1'
  have hhR : D.bankHeight n ≤ R := (div_le_one hR).mp hh.le
  have hs := (commonScale_pos hA hz b (D.localData.index n)).le
  have hconst := hn (-1) (by norm_num)
  have hsmall : ‖((-1 : ℂ) / (R : ℂ))‖ ^ k ≤ 1 := by
    rw [norm_div, norm_neg, norm_one, Complex.norm_of_nonneg hR.le]
    exact pow_le_one₀ (by positivity) ((div_le_one hR).mpr hR1')
  refine ⟨?_, ?_⟩
  · intro t htmem
    have htabs : |t| ≤ |v n| := by
      simpa only [zero_sub, abs_neg] using abs_sub_right_of_mem_uIcc (uIoc_subset_uIcc htmem)
    have hp := norm_lateral_bank_power_le (by omega : 0 < r) hA b z (D.localData.index n) k hR
      (u := -1) le_rfl (htabs.trans (hvn.trans (le_abs_self _))) (htabs.trans (hvn.trans hhR))
    rw [norm_mul, Complex.norm_I, one_mul]
    change ‖D.bankIntegrand b k n t (-1)‖ ≤ _
    calc
      _ ≤ (2 : ℝ)^k * Real.exp (D.bankCost n) *
          (‖signedKernel (-1) r b A z 0 (D.localData.index n) (-1)‖ +
            ‖((-1 : ℂ) / (R : ℂ))^k * signedKernel (-1) r b A z 0 (D.localData.index n) (-1)‖) := by
        simpa only [bankIntegrand, bankCost, Complex.ofReal_neg, Complex.ofReal_one] using hp
      _ ≤ (2 : ℝ)^k * Real.exp (D.bankCost n) * (2 * ‖signedKernel (-1) r b A z 0 (D.localData.index n) (-1)‖) := by
        rw [norm_mul, norm_pow]
        gcongr
        nlinarith [norm_nonneg (signedKernel (-1) r b A z 0 (D.localData.index n) (-1))]
      _ ≤ (2 : ℝ)^k * Real.exp (D.bankCost n) *
          (2 * (B * commonScale r b A z (D.localData.index n) * Real.exp (C * (1 + Real.log (D.localData.index n : ℝ)))) ) := by
        gcongr
        simpa only [Complex.ofReal_neg, Complex.ofReal_one] using hconst
      _ = _ := by dsimp only [finiteCost]; rw [zero_mul, add_zero, Real.exp_add, pow_succ]; ring
  · rw [zero_sub, abs_neg, one_mul]
    linarith

theorem realFiniteSegment_vanish (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) :
    Tendsto (fun n => D.realNormalizer b n * ∫ u in (-1 : ℝ)..(1 / 2 : ℝ),
      ((u : ℂ) / (largeScale r (D.localData.index n) : ℂ))^k * signedKernel (-1) r b A z 0 (D.localData.index n) u)
      atTop (𝓝 0) := by
  obtain ⟨B, hB, C, hC, hb⟩ := D.model_finite_real_bound (by omega : 0 < r) hA hz b
  apply D.finite_integral_vanish hr hA hz b C 0 (L := 2) hB (by norm_num)
  filter_upwards [hb, ((largeScale_tendsto (by omega : 1 < r)).comp D.localData.index_tendsto).eventually
    (eventually_ge_atTop (1 : ℝ))] with n hn hR
  have hRp : 0 < largeScale r (D.localData.index n) := zero_lt_one.trans_le hR
  have hcost : 0 ≤ D.bankCost n := by
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    dsimp only [bankCost]
    exact mul_nonneg (by linarith) (by positivity)
  constructor
  · intro u hu
    have hu' : u ∈ Icc (-1 : ℝ) (1 / 2) := by
      have h := uIoc_subset_uIcc hu
      rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1 / 2)] at h
    have hweight : ‖(u : ℂ) / (largeScale r (D.localData.index n) : ℂ)‖^k ≤ 1 := by
      apply pow_le_one₀ (norm_nonneg _)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_of_nonneg hRp.le]
      apply (div_le_one hRp).mpr
      exact (abs_le.mpr ⟨hu'.1, by linarith [hu'.2]⟩ : |u| ≤ 1).trans hR
    rw [norm_mul, norm_pow]
    calc
      _ ≤ ‖signedKernel (-1) r b A z 0 (D.localData.index n) u‖ := mul_le_of_le_one_left (norm_nonneg _) hweight
      _ ≤ B * commonScale r b A z (D.localData.index n) * Real.exp (C * (1 + Real.log (D.localData.index n : ℝ))) := hn u hu'
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hB (commonScale_pos hA hz b _).le)
        dsimp only [finiteCost]
        linarith
  · norm_num only [sub_neg_eq_add] 
    nlinarith

end ThisWork.LateralLocalData
