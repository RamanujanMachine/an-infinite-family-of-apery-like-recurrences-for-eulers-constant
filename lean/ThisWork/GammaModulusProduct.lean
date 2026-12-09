module

public import ThisWork.GammaModulus
public import ThisWork.DigammaBound

/-! Vertical modulus bounds from the Gauss product for Gamma. -/

@[expose] public section
namespace ThisWork.Analytic

open Filter Finset
open scoped Topology

theorem gammaSeq_norm_ratio {a v : ℝ} (ha : 0 < a) {n : ℕ} (hn : n ≠ 0) :
    ‖Complex.GammaSeq (a : ℂ) n‖ / ‖Complex.GammaSeq ((a : ℂ) + (v : ℂ) * Complex.I) n‖ =
      ∏ k ∈ range (n + 1), ‖(a : ℂ) + (v : ℂ) * Complex.I + (k : ℂ)‖ / (a + k) := by
  unfold Complex.GammaSeq
  simp only [norm_div, norm_mul, norm_prod]
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have habs (k : ℕ) : |a + (k : ℝ)| = a + k := abs_of_pos (by positivity)
  simp only [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnR,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    mul_zero, zero_mul, sub_zero, add_zero, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_eq_abs, habs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)]
  rw [Finset.prod_div_distrib]
  have hp : (∏ k ∈ range (n + 1), (a + (k : ℝ))) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun k _ => by positivity)
  have hq : (∏ k ∈ range (n + 1), ‖(a : ℂ) + (v : ℂ) * Complex.I + (k : ℂ)‖) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun k _ => norm_ne_zero_iff.mpr (shifted_ne_zero_of_re_pos (by simpa using ha) k))
  field_simp [hp, hq, (Real.rpow_pos_of_pos hnR a).ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

private theorem gammaSeq_log_norm_ratio {a v : ℝ} (ha : 0 < a) {n : ℕ} (hn : n ≠ 0) :
    2 * Real.log (‖Complex.GammaSeq (a : ℂ) n‖ /
      ‖Complex.GammaSeq ((a : ℂ) + (v : ℂ) * Complex.I) n‖) =
      ∑ k ∈ range (n + 1), Real.log (1 + v ^ 2 / (a + (k : ℝ)) ^ 2) := by
  rw [gammaSeq_norm_ratio ha hn, Real.log_prod]
  · rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, div_pow, Complex.sq_norm,
      Complex.normSq_apply]
    congr 1
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    have hk : 0 < a + (k : ℝ) := by positivity
    field_simp
  · intro k _
    exact div_ne_zero (norm_ne_zero_iff.mpr
      (shifted_ne_zero_of_re_pos (by simpa using ha) k)) (by positivity)

private theorem sum_inv_sq_le_of_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∑ k ∈ range (n + 1), 1 / (a + (k : ℝ)) ^ 2) ≤ 1 / a ^ 2 + 1 / a := by
  rw [sum_range_succ']
  have h := sum_inv_sq_le (a := a + 1) (by linarith) n
  simp only [Nat.cast_succ, Nat.cast_zero, add_zero]
  simpa only [add_assoc, add_comm (1 : ℝ), add_sub_cancel_right, add_left_comm (1 : ℝ)]
    using (add_le_add_left h (1 / a ^ 2)).trans_eq (add_comm _ _)

/-- The upper logarithmic modulus bound from Euler's Gamma product,
valid throughout the positive real half-plane. -/
theorem log_norm_Gamma_vertical_ratio_le {a v : ℝ} (ha : 0 < a) :
    Real.log (‖Complex.Gamma (a : ℂ)‖ /
      ‖Complex.Gamma ((a : ℂ) + (v : ℂ) * Complex.I)‖) ≤
      v ^ 2 / 2 * (1 / a ^ 2 + 1 / a) := by
  have hz : 0 < ((a : ℂ) + (v : ℂ) * Complex.I).re := by simpa using ha
  have hw : 0 < (a : ℂ).re := by simpa using ha
  have hnz := norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz)
  have hnz' := norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hw)
  have hlim := ((Complex.GammaSeq_tendsto_Gamma (a : ℂ)).norm.div
    (Complex.GammaSeq_tendsto_Gamma ((a : ℂ) + (v : ℂ) * Complex.I)).norm hnz).log
      (div_ne_zero hnz' hnz)
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hb : (∑ k ∈ range (n + 1), Real.log (1 + v ^ 2 / (a + (k : ℝ)) ^ 2)) ≤
      v ^ 2 * (1 / a ^ 2 + 1 / a) := by
    calc
      _ ≤ ∑ k ∈ range (n + 1), v ^ 2 * (1 / (a + (k : ℝ)) ^ 2) := by
        apply sum_le_sum
        intro k _
        simpa [div_eq_mul_inv] using
          (Real.log_le_sub_one_of_pos (show 0 < 1 + v ^ 2 / (a + (k : ℝ)) ^ 2 by positivity))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inv_sq_le_of_pos ha n) (sq_nonneg v)
  rw [← gammaSeq_log_norm_ratio ha hn.ne'] at hb
  change Real.log (‖Complex.GammaSeq (a : ℂ) n‖ / ‖Complex.GammaSeq ((a : ℂ) + (v : ℂ) * Complex.I) n‖) ≤ _
  linarith

end ThisWork.Analytic
