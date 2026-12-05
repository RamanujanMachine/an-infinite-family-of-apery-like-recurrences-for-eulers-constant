module

public import ThisWork.GrowthRates

/-! Stability of a logarithmic growth rate under bounded conditioning and
strictly smaller perturbations. -/

@[expose] public section
namespace ThisWork

open Filter Asymptotics
open scoped Topology

theorem logarithmic_error_of_comparison {x K L U : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hU : 0 < U) (hl : K ≤ L * x) (hu : x ≤ U * K) :
    0 < x ∧ |Real.log x - Real.log K| ≤ max (Real.log L) (Real.log U) := by
  have hx : 0 < x := by
    by_contra! hx
    exact (not_le_of_gt hK) (hl.trans (mul_nonpos_of_nonneg_of_nonpos hL.le hx))
  have hlo := Real.log_le_log hK hl
  have hup := Real.log_le_log hx hu
  rw [Real.log_mul hL.ne' hx.ne'] at hlo
  rw [Real.log_mul hU.ne' hK.ne'] at hup
  exact ⟨hx, abs_le.mpr ⟨by linarith [le_max_left (Real.log L) (Real.log U)],
    by linarith [le_max_right (Real.log L) (Real.log U)]⟩⟩

theorem HasLogNormGrowth.of_polynomial_comparison
    {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {r : ℕ} (hr : 3 ≤ r) {s : ℕ → ℝ} {a : ℝ} {v : ℕ → V} {w : ℕ → W}
    (hw : HasLogNormGrowth r s a w) {L U : ℝ} (hL : 0 < L) (hU : 0 < U) (p q : ℕ)
    (hcomp : ∀ᶠ n : ℕ in atTop, ‖w n‖ ≤ L * (n : ℝ) ^ p * ‖v n‖ ∧
      ‖v n‖ ≤ U * (n : ℝ) ^ q * ‖w n‖) : HasLogNormGrowth r s a v := by
  obtain ⟨C, hC, hb⟩ := hw
  let Q := |Real.log L| + |Real.log U| + (p : ℝ) + (q : ℝ)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  refine ⟨C + Q * (2 * ((r : ℝ) + 1)), by positivity, ?_⟩
  filter_upwards [hb, hcomp, eventually_ge_atTop (1 : ℕ)] with n hn hc hn1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨hv, he⟩ := logarithmic_error_of_comparison hn.1
    (mul_pos hL (pow_pos hn0 p)) (mul_pos hU (pow_pos hn0 q)) hc.1 hc.2
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hbound : max (Real.log (L * (n : ℝ)^p)) (Real.log (U * (n : ℝ)^q)) ≤
      Q * (1 + Real.log (n : ℝ)) := by
    rw [Real.log_mul hL.ne' (pow_pos hn0 p).ne', Real.log_mul hU.ne' (pow_pos hn0 q).ne',
      Real.log_pow, Real.log_pow]
    apply max_le <;> dsimp only [Q] <;>
      nlinarith [le_abs_self (Real.log L), le_abs_self (Real.log U),
        abs_nonneg (Real.log L), abs_nonneg (Real.log U), Nat.cast_nonneg (α := ℝ) p,
        Nat.cast_nonneg (α := ℝ) q, mul_nonneg (abs_nonneg (Real.log L)) hlogn,
        mul_nonneg (abs_nonneg (Real.log U)) hlogn,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) p) hlogn, mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hlogn]
  refine ⟨hv, ?_⟩
  have herr := he.trans (hbound.trans
    (mul_le_mul_of_nonneg_left (one_add_log_nat_le_errorScale hr hn1) hQ))
  have ht := abs_add_le (Real.log ‖v n‖ - Real.log ‖w n‖)
    (Real.log ‖w n‖ - Real.log (s n) - a * largeScale r n)
  have hid : (Real.log ‖v n‖ - Real.log ‖w n‖) +
      (Real.log ‖w n‖ - Real.log (s n) - a * largeScale r n) =
        Real.log ‖v n‖ - Real.log (s n) - a * largeScale r n := by ring
  rw [hid] at ht
  nlinarith [hn.2]

/-- A scalar normalized to one inherits the growth of its inverse normalizer.
Only a bounded scalar comparison is needed. -/
theorem HasLogNormGrowth.of_normalized_tendsto_one {r : ℕ} (hr : 3 ≤ r)
    {s : ℕ → ℝ} {a : ℝ} {w u : ℕ → ℂ} (hw : HasLogNormGrowth r s a w)
    (h : Tendsto (fun n => (w n)⁻¹ * u n) atTop (𝓝 1)) : HasLogNormGrowth r s a u := by
  apply hw.of_polynomial_comparison hr (L := 2) (U := 2) (by norm_num) (by norm_num) 0 0
  have hn := h.norm
  simp only [norm_one] at hn
  filter_upwards [hw.choose_spec.2,
    hn.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))]
    with n hw hn
  have hlo : (1 / 2 : ℝ) < ‖u n‖ / ‖w n‖ := by
    simpa only [norm_mul, norm_inv, div_eq_mul_inv, mul_comm] using hn.1
  have hhi : ‖u n‖ / ‖w n‖ < 2 := by
    simpa only [norm_mul, norm_inv, div_eq_mul_inv, mul_comm] using hn.2
  simp only [pow_zero, mul_one]
  exact ⟨by nlinarith [(lt_div_iff₀ hw.1).mp hlo], ((div_lt_iff₀ hw.1).mp hhi).le⟩

theorem HasLogNormGrowth.add_smaller
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {r : ℕ} (hr : 3 ≤ r) {s : ℕ → ℝ} {a : ℝ} {v u : ℕ → V}
    (hv : HasLogNormGrowth r s a v) (hu : u =o[atTop] v) {c : ℂ} (hc : c ≠ 0) :
    HasLogNormGrowth r s a (fun n => c • v n + u n) := by
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  apply hv.of_polynomial_comparison hr (L := (‖c‖ / 2)⁻¹) (U := 2 * ‖c‖)
    (by positivity) (by positivity) 0 0
  filter_upwards [hu.bound (show 0 < ‖c‖ / 2 by positivity)] with n hn
  simp only [pow_zero, mul_one]
  have hlo := norm_sub_le (c • v n + u n) (u n)
  rw [add_sub_cancel_right, norm_smul] at hlo
  have hup := norm_add_le (c • v n) (u n)
  rw [norm_smul] at hup
  have hl : (‖c‖ / 2) * ‖v n‖ ≤ ‖c • v n + u n‖ := by linarith
  constructor
  · have h := (le_div_iff₀ (show 0 < ‖c‖ / 2 by positivity)).mpr (by simpa only [mul_comm] using hl)
    simpa only [div_eq_mul_inv, mul_comm] using h
  · nlinarith [norm_nonneg (v n)]

end ThisWork
