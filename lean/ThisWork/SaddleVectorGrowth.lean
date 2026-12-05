module

public import ThisWork.PowerMomentNorms
public import ThisWork.GrowthStability

/-! Scalar saddle growth and normalized moments determine vector growth. -/

@[expose] public section
namespace ThisWork

open Filter
open scoped Topology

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
  apply hw.of_polynomial_comparison hr (L := 2) (U := M) (by norm_num) hM 0 (r - 1)
  filter_upwards [hw.choose_spec.2, hc.norm.eventually_lt_const (lt_add_one ‖L‖),
    hc0.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    (largeScale_tendsto (by omega : 1 < r)).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with n hnW hnB hn0 hnR hn1
  simp only [pow_zero, mul_one]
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
