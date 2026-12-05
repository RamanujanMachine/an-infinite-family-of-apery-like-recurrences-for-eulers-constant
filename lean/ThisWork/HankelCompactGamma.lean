module

public import ThisWork.GammaModulus

/-! A height-independent Gamma bound on the finite parts of a widened
Hankel contour. Poles are avoided by the bank height or the fixed right edge. -/

@[expose] public section
namespace ThisWork.Analytic

open Set Metric

theorem upperGamma_norm_le_real_product {r : ℕ} {A : Fin (r - 1) → ℝ}
    (hA : ∀ i, 0 < A i) (n : ℕ) {x : ℂ} (hx : x.re < 1) :
    ‖∏ i, Complex.Gamma ((A i : ℂ) * n - x + 1)‖ ≤
      ‖∏ i, Complex.Gamma ((A i : ℂ) * n - (x.re : ℂ) + 1)‖ := by
  rw [norm_prod, norm_prod]
  apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
  intro i _
  have hp : 0 < ((A i : ℂ) * n - x + 1).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.natCast_re, Complex.ofReal_im, Complex.natCast_im, mul_zero, sub_zero, Complex.one_re]
    nlinarith [hA i, Nat.cast_nonneg (α := ℝ) n]
  have he : (A i : ℂ) * n - (x.re : ℂ) + 1 =
      ((((A i : ℂ) * n - x + 1).re : ℝ) : ℂ) := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.natCast_re, Complex.ofReal_im, Complex.natCast_im, mul_zero, sub_zero, Complex.one_re]
    push_cast
    ring
  calc
    _ ≤ Real.Gamma (((A i : ℂ) * n - x + 1).re) := norm_Gamma_le_real hp
    _ = _ := by rw [he, Complex.Gamma_ofReal, Complex.norm_of_nonneg (Real.Gamma_pos_of_pos hp).le]

theorem uniform_Gamma_finiteHankel : ∃ B ≥ 1, ∀ x : ℂ,
    x.re ∈ Icc (-1 : ℝ) (1 / 2) → (1 ≤ |x.im| ∨ x.re = 1 / 2) → ‖Complex.Gamma x‖ ≤ B := by
  have hc : ContinuousOn (fun a : ℝ => ‖Complex.Gamma (a : ℂ)‖) (Icc (1 : ℝ) 3) := by
    intro a ha
    exact ((Complex.hasDerivAt_Gamma_of_re_pos (by simpa using (show 0 < a by linarith [ha.1]))).continuousAt.comp
      (Complex.continuous_ofReal.continuousAt)).norm.continuousWithinAt
  obtain ⟨B, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let C := max 1 (max B (Real.Gamma (1 / 2 : ℝ)))
  refine ⟨C, le_max_left _ _, fun x hx hsafe => ?_⟩
  rcases hsafe with hy | hright
  · have hx0 : x ≠ 0 := by intro he; simp only [he, Complex.zero_im, abs_zero] at hy; linarith
    have hx1 : x + 1 ≠ 0 := by
      intro he
      have h := congrArg Complex.im he
      simp only [Complex.add_im, Complex.one_im, add_zero, Complex.zero_im] at h
      rw [h, abs_zero] at hy
      linarith
    have hrec : Complex.Gamma (x + 2) = (x + 1) * x * Complex.Gamma x := by
      rw [show x + 2 = (x + 1) + 1 by ring, Complex.Gamma_add_one _ hx1, Complex.Gamma_add_one _ hx0]
      ring
    have hxnorm : 1 ≤ ‖x‖ := hy.trans (Complex.abs_im_le_norm x)
    have hx1norm : 1 ≤ ‖x + 1‖ := by
      have h : 1 ≤ |(x + 1).im| := by simpa only [Complex.add_im, Complex.one_im, add_zero] using hy
      exact h.trans (Complex.abs_im_le_norm (x + 1))
    have hprod : 1 ≤ ‖x + 1‖ * ‖x‖ := one_le_mul_of_one_le_of_one_le hx1norm hxnorm
    have ha : x.re + 2 ∈ Icc (1 : ℝ) 3 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hreal : Real.Gamma (x.re + 2) ≤ B := by
      have h := hb (x.re + 2) ha
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Complex.Gamma_ofReal,
        Complex.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith [ha.1])).le] at h
      exact h
    have hrea : (x + 2).re = x.re + 2 := by norm_num [Complex.add_re]
    calc
      _ ≤ (‖x + 1‖ * ‖x‖) * ‖Complex.Gamma x‖ := le_mul_of_one_le_left (norm_nonneg _) hprod
      _ = ‖Complex.Gamma (x + 2)‖ := by rw [hrec, norm_mul, norm_mul]
      _ ≤ Real.Gamma (x.re + 2) := by
        simpa only [hrea] using
          norm_Gamma_le_real (s := x + 2) (by rw [hrea]; linarith [hx.1])
      _ ≤ B := hreal
      _ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  · have hp : 0 < x.re := by rw [hright]; norm_num
    calc
      _ ≤ Real.Gamma x.re := norm_Gamma_le_real hp
      _ = Real.Gamma (1 / 2 : ℝ) := by rw [hright]
      _ ≤ C := (le_max_right _ _).trans (le_max_right _ _)

end ThisWork.Analytic
