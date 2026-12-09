module

public import ThisWork.LateralEquation
public import ThisWork.GammaModulusProduct

/-! Vertical displacement estimates for the reflected kernel. -/

@[expose] public section
namespace ThisWork

open Set Filter
open scoped Topology

theorem log_norm_lateralKernel {r : ℕ} {A : Fin (r - 1) → ℝ}
    (hA : ∀ i, 0 < A i) (b : ℕ) (z : ℝ) (n : ℕ) {x : ℂ} (hx : x.re < 1) :
    Real.log ‖signedKernel (-1) r b A z 0 n x‖ =
      -(r : ℝ) * Real.log ‖Complex.Gamma (1 - x)‖ +
        (∑ i, Real.log ‖Complex.Gamma ((A i : ℂ) * n - x + 1)‖) +
        Real.log z * ((b : ℝ) * n - x.re) := by
  have hd := left_mem_signedKernelDomain hA n hx
  have h := log_norm_signedKernel (ε := -1) b z 0 n hd.1 hd.2
  norm_num only [Int.cast_neg, Int.cast_one, neg_one_mul, gammaArgument_neg_one,
    Int.cast_zero, mul_zero, Complex.zero_re, add_zero] at h
  convert h using 1; simp [Complex.mul_re, Complex.sub_re]

/-- The upper Gamma factors can only decrease in modulus on a vertical
line. Only the reciprocal lower Gamma factor incurs a displacement cost. -/
theorem log_norm_lateralKernel_vertical_upper {r : ℕ}
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (b n : ℕ) (z : ℝ)
    {u v : ℝ} (hu : u < 1) :
    Real.log ‖signedKernel (-1) r b A z 0 n ((u : ℂ) + (v : ℂ) * Complex.I)‖ -
      Real.log ‖signedKernel (-1) r b A z 0 n u‖ ≤
      (r : ℝ) * (v ^ 2 / 2 * (1 / (1 - u) ^ 2 + 1 / (1 - u))) := by
  let x : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
  have hrx : x.re = u := by simp [x]
  rw [log_norm_lateralKernel hA b z n (show x.re < 1 by rw [hrx]; exact hu),
    log_norm_lateralKernel hA b z n (by simpa using hu), hrx, Complex.ofReal_re]
  have ha : 0 < 1 - u := by linarith
  have hb := Analytic.log_norm_Gamma_vertical_ratio_le (v := -v) ha
  have harg : ((1 - u : ℝ) : ℂ) + ((-v : ℝ) : ℂ) * Complex.I = 1 - x := by
    push_cast
    dsimp [x]
    ring
  rw [harg, Complex.ofReal_sub, Complex.ofReal_one, neg_sq,
    Real.log_div (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa using ha)))
      (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa [hrx] using ha)))] at hb
  have hupper : (∑ i, Real.log ‖Complex.Gamma ((A i : ℂ) * n - x + 1)‖) ≤
      ∑ i, Real.log ‖Complex.Gamma ((A i : ℂ) * n - (u : ℂ) + 1)‖ := by
    apply Finset.sum_le_sum
    intro i _
    let w := (A i : ℂ) * n - x + 1
    have hw : w.re = A i * n - u + 1 := by simp [w, hrx, Complex.mul_re]
    have hp : 0 < w.re := by
      rw [hw]
      nlinarith [hA i, Nat.cast_nonneg (α := ℝ) n]
    apply Real.log_le_log (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hp))
    have h := Analytic.norm_Gamma_le_real hp
    rw [hw] at h
    have he : (A i : ℂ) * n - (u : ℂ) + 1 = ((A i * (n : ℝ) - u + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.Gamma_pos_of_pos (show 0 < A i * (n : ℝ) - u + 1 by rwa [← hw]))]
    exact h
  have h := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg r)
  linarith

theorem norm_lateralKernel_vertical_product {r : ℕ}
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (b n : ℕ) (z : ℝ)
    {u v : ℝ} (hu : u < 1) :
    ‖signedKernel (-1) r b A z 0 n ((u : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      ‖signedKernel (-1) r b A z 0 n u‖ * Real.exp
        ((r : ℝ) * (v ^ 2 / 2 * (1 / (1 - u) ^ 2 + 1 / (1 - u)))) := by
  have h := log_norm_lateralKernel_vertical_upper hA b n z (v := v) hu
  have hpos := norm_pos_iff.mpr (lateralKernel_ne_zero_of_re_lt_one hA b z n (x := (u : ℂ)) (by simpa using hu))
  rw [← Real.exp_log hpos, ← Real.exp_add]
  exact (Real.le_exp_log _).trans (Real.exp_le_exp.mpr (by linarith))

end ThisWork
