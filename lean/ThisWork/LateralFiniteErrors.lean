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
  C * (1 + Real.log (D.localData.index n : ℝ)) + E * D.bankHeight n + 2 * D.bankCost n

theorem finiteCost_scaled_tendsto (hr : 3 ≤ r) (C E : ℝ) :
    Tendsto (fun n => D.finiteCost C E n / largeScale r (D.localData.index n)) atTop (𝓝 0) := by
  have ht := (((one_add_log_nat_scaled_tendsto hr).comp D.localData.index_tendsto).const_mul C).add
    ((((mesoscopicHeight_scaled_ratio (by omega : 1 < r)).comp D.localData.index_tendsto).const_mul E))
  have ht' := ht.add ((D.bankCost_scaled_tendsto (by omega)).const_mul 2)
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
  obtain ⟨B, hB, C, _, hb⟩ := D.model_finite_real_bound (by omega : 0 < r) hA hz b
  apply D.finite_integral_vanish hr hA hz b C 0 (B := (2 : ℝ)^k * B) (L := 1)
    (by positivity) zero_le_one v (fun _ => 0)
  filter_upwards [hv, hb,
    ((largeScale_tendsto (by omega : 1 < r)).comp D.localData.index_tendsto).eventually_ge_atTop (1 : ℝ),
    ((mesoscopicHeight_scaled_ratio (by omega : 1 < r)).comp D.localData.index_tendsto).eventually_lt_const
      (show (0 : ℝ) < 1 by norm_num)] with n hvn hn hR1 hh
  let R := largeScale r (D.localData.index n)
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hhR : D.bankHeight n ≤ R := ((div_lt_one hR).mp hh).le
  have hr₂ : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
  have hh₀ := D.bankHeight_nonneg n
  refine ⟨fun t ht => ?_, ?_⟩
  · have htH : |t| ≤ D.bankHeight n :=
      (by simpa only [zero_sub, abs_neg] using
        abs_sub_right_of_mem_uIcc (uIoc_subset_uIcc ht) : |t| ≤ |v n|).trans hvn
    let x : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hpow : ‖x / (R : ℂ)‖ ≤ 2 := by
      rw [norm_div, Complex.norm_of_nonneg hR.le, div_le_iff₀ hR]
      dsimp only [x]
      apply (norm_add_le _ _).trans
      simp
      have h₁ : 1 ≤ R := hR1
      linarith [htH.trans hhR]
    have hcost : (r : ℝ) * (t ^ 2 / 2 * (1 / (1 - 1/2)^2 + 1 / (1 - 1/2))) ≤ 2 * D.bankCost n := by
      have hsq : t^2 ≤ D.bankHeight n ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg _) htH _
      have hr₀ : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
      have hcoef : 3 * (r : ℝ) ≤ 2 * (2 * (r : ℝ) - 1) := by linarith
      norm_num only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        show 1 / ((1 / 2 : ℝ)^2) + 1 / (1 / 2) = 6 by norm_num]
      rw [bankCost, abs_of_nonneg hh₀]
      nlinarith only [mul_le_mul_of_nonneg_left hsq hr₀,
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg (D.bankHeight n)),
        mul_nonneg (show 0 ≤ 2 * (r : ℝ) - 1 by linarith) hh₀]
    have hV := norm_lateralKernel_vertical_product hA b (D.localData.index n) z
      (v := t) (by norm_num : (1 / 2 : ℝ) < 1)
    have hbase := hn (1 / 2) (by norm_num)
    rw [norm_mul, Complex.norm_I, one_mul]
    change ‖(x / (R : ℂ))^k * signedKernel (-1) r b A z 0 (D.localData.index n) x‖ ≤ _
    rw [norm_mul, norm_pow]
    calc
      _ ≤ (2 : ℝ)^k *
          ((B * commonScale r b A z (D.localData.index n) *
            Real.exp (C * (1 + Real.log (D.localData.index n : ℝ)))) *
              Real.exp (2 * D.bankCost n)) := by
        apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hpow k) _ (norm_nonneg _) (by positivity)
        exact hV.trans (mul_le_mul hbase (Real.exp_le_exp.mpr hcost) (Real.exp_nonneg _)
          (by positivity [commonScale_pos hA hz b (D.localData.index n)]))
      _ = _ := by dsimp only [finiteCost]; rw [zero_mul, add_zero, Real.exp_add]; ring
  · simpa only [zero_sub, abs_neg, one_mul] using (hvn.trans hhR).trans (le_add_of_nonneg_left zero_le_one)

end ThisWork.LateralLocalData
