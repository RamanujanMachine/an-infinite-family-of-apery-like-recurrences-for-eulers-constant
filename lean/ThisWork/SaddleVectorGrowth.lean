module

public import ThisWork.OffCutGrowth
public import ThisWork.GrowthStability

/-! Scalar saddle growth and normalized moments determine vector growth. -/

@[expose] public section
namespace ThisWork

open Filter
open scoped Topology

theorem HasLogNormGrowth.of_polynomial_comparison
    {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {r : ℕ} (hr : 3 ≤ r) {s : ℕ → ℝ} {a : ℝ} {v : ℕ → V} {w : ℕ → W}
    (hw : HasLogNormGrowth r s a w) {L U : ℝ} (hL : 0 < L) (hU : 0 < U) (p : ℕ)
    (hcomp : ∀ᶠ n : ℕ in atTop, ‖w n‖ ≤ L * ‖v n‖ ∧
      ‖v n‖ ≤ U * (n : ℝ) ^ p * ‖w n‖) : HasLogNormGrowth r s a v := by
  obtain ⟨C, hC, hb⟩ := hw
  let Q := |Real.log L| + |Real.log U| + (p : ℝ)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  refine ⟨C + Q * (2 * ((r : ℝ) + 1)), by positivity, ?_⟩
  filter_upwards [hb, hcomp, eventually_ge_atTop (1 : ℕ)] with n hn hc hn1
  have he := logarithmic_error_of_polynomial_bounds hL hU hn.1 hn1 hc.1 hc.2
  refine ⟨he.1, ?_⟩
  have herr := he.2.trans (mul_le_mul_of_nonneg_left (one_add_log_nat_le_errorScale hr hn1) hQ)
  have ht := abs_add_le (Real.log ‖v n‖ - Real.log ‖w n‖)
    (Real.log ‖w n‖ - Real.log (s n) - a * largeScale r n)
  have hid : (Real.log ‖v n‖ - Real.log ‖w n‖) +
      (Real.log ‖w n‖ - Real.log (s n) - a * largeScale r n) =
        Real.log ‖v n‖ - Real.log (s n) - a * largeScale r n := by ring
  rw [hid] at ht
  nlinarith [hn.2]

/-- Recover scalar growth when its polynomially weighted size bounds the vector. -/
theorem HasLogNormGrowth.of_polynomial_lower_bound
    {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {r : ℕ} (hr : 3 ≤ r) {s : ℕ → ℝ} {a : ℝ} {v : ℕ → V} {w : ℕ → W}
    (hw : HasLogNormGrowth r s a w) {U : ℝ} (hU : 0 < U) (p : ℕ)
    (hb : ∀ᶠ n : ℕ in atTop, ‖v n‖ ≤ ‖w n‖ ∧ ‖w n‖ ≤ U * (n : ℝ) ^ p * ‖v n‖) :
    HasLogNormGrowth r s a v := by
  obtain ⟨C, hC, hw⟩ := hw
  let Q := |Real.log U| + (p : ℝ)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  refine ⟨C + Q * (2 * ((r : ℝ) + 1)), by positivity, ?_⟩
  filter_upwards [hw, hb, eventually_ge_atTop (1 : ℕ)] with n hn hc hn1
  have hv : 0 < ‖v n‖ := by
    by_contra! hz
    exact (not_le_of_gt hn.1) (hc.2.trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ U * (n : ℝ) ^ p) hz))
  have he := logarithmic_error_of_polynomial_bounds (by norm_num : (0 : ℝ) < 1) hU hv hn1
    (by simpa only [one_mul] using hc.1) hc.2
  simp only [Real.log_one, abs_zero, zero_add] at he
  have herr := he.2.trans (mul_le_mul_of_nonneg_left (one_add_log_nat_le_errorScale hr hn1) hQ)
  refine ⟨hv, ?_⟩
  have ht := abs_add_le (Real.log ‖v n‖ - Real.log ‖w n‖)
    (Real.log ‖w n‖ - Real.log (s n) - a * largeScale r n)
  rw [abs_sub_comm (Real.log ‖v n‖) (Real.log ‖w n‖)] at ht
  have hid : (Real.log ‖v n‖ - Real.log ‖w n‖) +
      (Real.log ‖w n‖ - Real.log (s n) - a * largeScale r n) =
        Real.log ‖v n‖ - Real.log (s n) - a * largeScale r n := by ring
  rw [hid] at ht
  nlinarith [hn.2]

/-- The zeroth normalized moment supplies the lower bound; all moments
supply the polynomial upper bound. -/
theorem vector_growth_of_normalized_moments {r : ℕ} (hr : 3 ≤ r)
    {s : ℕ → ℝ} {a : ℝ} {w : ℕ → ℂ} (hw : HasLogNormGrowth r s a w)
    (v : ℕ → Fin r → ℂ) (ζ : ℂ)
    (hlim : ∀ k : Fin r, Tendsto (fun n => (w n)⁻¹ * powerMomentTransform r n (v n) k)
      atTop (𝓝 (ζ ^ k.val))) : HasLogNormGrowth r s a v := by
  let L : Fin r → ℂ := fun k => ζ ^ k.val
  let M := ‖L‖ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hc : Tendsto (fun n => fun k => (w n)⁻¹ * powerMomentTransform r n (v n) k)
      atTop (𝓝 L) := tendsto_pi_nhds.mpr hlim
  let zero : Fin r := ⟨0, by omega⟩
  have hc0 : Tendsto (fun n => ‖(w n)⁻¹ * v n zero‖) atTop (𝓝 1) := by
    simpa only [powerMomentTransform, LinearMap.coe_mk, AddHom.coe_mk, zero,
      pow_zero, inv_one, one_mul, norm_one] using (hlim zero).norm
  apply hw.of_polynomial_comparison hr (L := 2) (U := M) (by norm_num) hM (r - 1)
  filter_upwards [hw.choose_spec.2, hc.norm.eventually_lt_const (lt_add_one ‖L‖),
    hc0.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    (largeScale_tendsto (by omega : 1 < r)).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with n hnW hnB hn0 hnR hn1
  constructor
  · rw [norm_mul, norm_inv] at hn0
    have hd : (1 / 2 : ℝ) < ‖v n zero‖ / ‖w n‖ := by simpa only [div_eq_mul_inv, mul_comm] using hn0
    have hm := (lt_div_iff₀ hnW.1).mp hd
    nlinarith [norm_le_pi_norm (v n) zero]
  · have hcomponents (k : Fin r) : ‖(w n)⁻¹ * powerMomentTransform r n (v n) k‖ ≤ M :=
      (norm_le_pi_norm _ k).trans hnB.le
    have hv := norm_vector_le_of_normalized_power_moments (by omega : 0 < r) hn1 hnR
      hM.le (inv_ne_zero (norm_pos_iff.mp hnW.1)) (v n) hcomponents
    simpa only [inv_inv, mul_comm M] using hv

end ThisWork
