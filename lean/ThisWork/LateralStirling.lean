module

public import ThisWork.LateralVerticalBounds
public import ThisWork.SignedKernelNorm
public import ThisWork.KernelApproximation
public import ThisWork.HankelTails

/-! Pointwise Stirling estimates for the regular lateral model. The same
Gamma error bounds used off the cut provide its limiting phase. -/

@[expose] public section
namespace ThisWork

open Set

noncomputable def realSaddlePhase (c t : ℝ) : ℝ := t * (1 + Real.log (c / t))

theorem realSaddlePhase_strict_max {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hne : t ≠ c) :
    realSaddlePhase c t < c := by
  have hct : c / t ≠ 1 := by intro he; exact hne ((div_eq_one_iff_eq ht.ne').mp he).symm
  have h := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hc ht) hct) ht
  have hm : t * (c / t) = c := by field_simp
  unfold realSaddlePhase
  nlinarith

theorem realSaddlePhase_self {c : ℝ} (hc : 0 < c) : realSaddlePhase c c = c := by
  simp [realSaddlePhase, hc.ne']

theorem lateralPhase_neg_real {r : ℕ} (hr : 0 < r) {A : Fin (r - 1) → ℝ} {z t : ℝ}
    (hA : ∀ i, 0 < A i) (hz : 0 < z) (ht : 0 < t) :
    (signedPhase (-1) r A z 0 (-(t : ℂ))).re = (r : ℝ) * realSaddlePhase (saddleScale r A z) t := by
  have hc := saddleScale_pos hA hz
  have hlog := log_saddleScale hr hA hz
  unfold signedPhase signedLimit realSaddlePhase
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, Int.cast_zero, mul_zero, add_zero]
  rw [neg_neg, ← Complex.ofReal_log ht.le, Real.log_div hc.ne' ht.ne']
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.natCast_re, Complex.natCast_im, Complex.re_sum,
    mul_zero, zero_mul, sub_zero, neg_zero]
  nlinarith


theorem lateralKernel_ofReal {r : ℕ} (b : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ) (n : ℕ) (t : ℝ) :
    signedKernel (-1) r b A z 0 n (t : ℂ) =
      (((Real.Gamma (1 - t))⁻¹ ^ r * (∏ i, Real.Gamma (A i * n - t + 1)) *
        Real.exp (Real.log z * ((b : ℝ) * n - t)) : ℝ) : ℂ) := by
  simp only [signedKernel, gammaArgument_neg_one, Int.neg_mul, one_mul, zpow_neg, zpow_natCast, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_prod, Complex.ofReal_exp, Complex.ofReal_sub,
    Complex.ofReal_natCast]
  simp only [← Complex.Gamma_ofReal]
  push_cast
  simp only [inv_pow]

theorem lateralKernel_real_pos {r : ℕ} {A : Fin (r - 1) → ℝ}
    (hA : ∀ i, 0 < A i) (b : ℕ) (z : ℝ) (n : ℕ) {t : ℝ} (ht : t < 1) :
    0 < (signedKernel (-1) r b A z 0 n (t : ℂ)).re := by
  rw [lateralKernel_ofReal, Complex.ofReal_re]
  apply mul_pos
  · apply mul_pos
    · exact pow_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))) _
    · apply Finset.prod_pos
      intro i _
      exact Real.Gamma_pos_of_pos (by nlinarith [hA i, Nat.cast_nonneg (α := ℝ) n])
  · exact Real.exp_pos _

end ThisWork
