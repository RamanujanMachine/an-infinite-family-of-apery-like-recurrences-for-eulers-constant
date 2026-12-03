module

public import ThisWork.TiltLocalization

/-! Polynomial moment tests for normalized horizontal banks. -/

@[expose] public section
namespace ThisWork.Analytic

open Set Filter MeasureTheory
open scoped Topology

/-- A polynomial moment error has an exponential envelope in its distance
from the limiting real saddle. -/
theorem complex_power_exp_bound {c a : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (k : ℕ) :
    ∃ K > 0, ∀ t : ℝ, 0 ≤ t → ∀ w : ℂ, ‖w‖ ≤ 1 + t →
      ‖w ^ k - (-(c : ℂ)) ^ k‖ ≤ K * Real.exp (a * |t - c|) := by
  obtain ⟨K, hK, hb⟩ := shifted_pow_le_exp_mul ha k
  let D := c + 2
  have hD : 0 < D := by dsimp only [D]; linarith
  refine ⟨2 * D ^ k * K, by positivity, ?_⟩
  intro t ht w hw
  have ht' : t ≤ c + |t - c| := by linarith [le_abs_self (t - c)]
  have hW : ‖w‖ ≤ D * (1 + |t - c|) := by
    dsimp only [D]
    nlinarith [abs_nonneg (t - c), mul_nonneg hc (abs_nonneg (t - c))]
  have hC : c ≤ D * (1 + |t - c|) := by
    dsimp only [D]
    nlinarith [abs_nonneg (t - c), mul_nonneg hc (abs_nonneg (t - c))]
  have hwp := pow_le_pow_left₀ (norm_nonneg w) hW k
  have hcp := pow_le_pow_left₀ hc hC k
  rw [mul_pow] at hwp hcp
  have hnorm := norm_sub_le (w ^ k) ((-(c : ℂ)) ^ k)
  simp only [norm_pow, norm_neg, Complex.norm_of_nonneg hc] at hnorm
  have he := mul_le_mul_of_nonneg_left (hb |t - c| (abs_nonneg _))
    (show 0 ≤ 2 * D ^ k by positivity)
  nlinarith

/-- Horizontal banks whose height is negligible after scaling have locally
small moment errors at the limiting saddle. -/
theorem bank_power_locally_small {c : ℝ} (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {R t y : ℝ}, 0 < R → |y| / R < δ → |t - c| < δ →
      ‖((-(t : ℂ)) + ((y / R : ℝ) : ℂ) * Complex.I) ^ k - (-(c : ℂ)) ^ k‖ ≤ ε := by
  obtain ⟨d, hd, hb⟩ := Metric.continuousAt_iff.mp
    ((continuous_pow k).continuousAt (x := (-(c : ℂ)))) ε hε
  refine ⟨d / 2, half_pos hd, ?_⟩
  intro R t y hR hy ht
  rw [← dist_eq_norm]
  apply (hb ?_).le
  rw [dist_eq_norm]
  have hn := norm_add_le (-(t : ℂ) + (c : ℂ)) (((y / R : ℝ) : ℂ) * Complex.I)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one, abs_div, abs_of_pos hR] at hn
  have heq : -(t : ℂ) + ((y / R : ℝ) : ℂ) * Complex.I - -(c : ℂ) =
      (-(t : ℂ) + (c : ℂ)) + ((y / R : ℝ) : ℂ) * Complex.I := by ring
  rw [heq]
  have hreal : ‖-(t : ℂ) + (c : ℂ)‖ = |t - c| := by
    rw [neg_add_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  rw [hreal] at hn
  linarith

end ThisWork.Analytic
