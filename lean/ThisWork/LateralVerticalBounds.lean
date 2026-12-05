module

public import ThisWork.LateralEquation
public import ThisWork.GammaVerticalBounds

/-! Vertical displacement estimates for the regular model. Unlike the old
fixed-height comparison, the height is arbitrary and its cost is explicit. -/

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

/-- All Gamma arguments are at least `1-u`, so the vertical cost is
`O_r((v²+|v|)/(1-u))` uniformly along the left part of a bank. -/
theorem log_norm_lateralKernel_vertical {r : ℕ} (hr : 0 < r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (b : ℕ) (z : ℝ) (n : ℕ)
    {u v : ℝ} (hu : u ≤ -1) :
    |Real.log ‖signedKernel (-1) r b A z 0 n ((u : ℂ) + (v : ℂ) * Complex.I)‖ -
      Real.log ‖signedKernel (-1) r b A z 0 n u‖| ≤
        (2 * (r : ℝ) - 1) * ((|v| ^ 2 + 2 * |v|) / (1 - u)) := by
  have hu1 : u < 1 := by linarith
  have hx : ((u : ℂ) + (v : ℂ) * Complex.I).re < 1 := by simpa using hu1
  rw [log_norm_lateralKernel hA b z n hx, log_norm_lateralKernel hA b z n (by simpa using hu1)]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
  have hbase := abs_log_norm_Gamma_vertical_sub_le (a := 1 - u) (b := -v) (by linarith : 2 ≤ 1 - u)
  have hlo : |Real.log ‖Complex.Gamma (1 - ((u : ℂ) + (v : ℂ) * Complex.I))‖ -
      Real.log ‖Complex.Gamma (1 - (u : ℂ))‖| ≤ (|v| ^ 2 + 2 * |v|) / (1 - u) := by
    have he : ((1 - u : ℝ) : ℂ) + ((-v : ℝ) : ℂ) * Complex.I =
        1 - ((u : ℂ) + (v : ℂ) * Complex.I) := by push_cast; ring
    have he0 : ((1 - u : ℝ) : ℂ) = 1 - (u : ℂ) := by push_cast; rfl
    rw [he, he0, abs_neg] at hbase
    exact hbase
  have hup (i : Fin (r - 1)) :
      |Real.log ‖Complex.Gamma ((A i : ℂ) * n - ((u : ℂ) + (v : ℂ) * Complex.I) + 1)‖ -
        Real.log ‖Complex.Gamma ((A i : ℂ) * n - (u : ℂ) + 1)‖| ≤
          (|v| ^ 2 + 2 * |v|) / (1 - u) := by
    have ha : 1 - u ≤ A i * n - u + 1 := by nlinarith [hA i, Nat.cast_nonneg (α := ℝ) n]
    have h := abs_log_norm_Gamma_vertical_sub_le (a := A i * n - u + 1) (b := -v) (by linarith : 2 ≤ A i * n - u + 1)
    have he : ((A i * n - u + 1 : ℝ) : ℂ) + ((-v : ℝ) : ℂ) * Complex.I =
        (A i : ℂ) * n - ((u : ℂ) + (v : ℂ) * Complex.I) + 1 := by push_cast; ring
    have he0 : ((A i * n - u + 1 : ℝ) : ℂ) = (A i : ℂ) * n - (u : ℂ) + 1 := by push_cast; ring
    rw [he, he0, abs_neg] at h
    exact h.trans (div_le_div_of_nonneg_left (by positivity) (by linarith : 0 < 1 - u) ha)
  have hsum := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum (fun i _ => hup i))
  have hnorm :
      |-(r : ℝ) * (Real.log ‖Complex.Gamma (1 - ((u : ℂ) + (v : ℂ) * Complex.I))‖ -
        Real.log ‖Complex.Gamma (1 - (u : ℂ))‖) +
        ∑ i, (Real.log ‖Complex.Gamma ((A i : ℂ) * n - ((u : ℂ) + (v : ℂ) * Complex.I) + 1)‖ -
          Real.log ‖Complex.Gamma ((A i : ℂ) * n - (u : ℂ) + 1)‖)| ≤
      (r : ℝ) * ((|v| ^ 2 + 2 * |v|) / (1 - u)) +
        ((r - 1 : ℕ) : ℝ) * ((|v| ^ 2 + 2 * |v|) / (1 - u)) := by
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg r)]
      exact mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)
    · simpa using hsum
  convert hnorm using 1
  · congr 1
    rw [Finset.sum_sub_distrib]
    ring
  · rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    ring

end ThisWork
