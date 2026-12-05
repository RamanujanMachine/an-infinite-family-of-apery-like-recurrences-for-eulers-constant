module

public import ThisWork.Kernel

/-! A regular local model on the left half-plane. The identity below is
pointwise: it does not replace the Hankel contour by a real integral and does
not discard either bank of that contour. -/

@[expose] public section
namespace ThisWork

/-- The small periodic variable on the lower bank. -/
noncomputable def lateralVariable (x : ℂ) : ℂ :=
  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * x))

theorem sin_eq_lateralVariable (x : ℂ) :
    Complex.sin ((Real.pi : ℂ) * x) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * x) * (1 - lateralVariable x) /
        (2 * Complex.I) := by
  have he : Complex.exp ((Real.pi : ℂ) * Complex.I * x) * lateralVariable x =
      Complex.exp (-((Real.pi : ℂ) * x) * Complex.I) := by
    rw [lateralVariable, ← Complex.exp_add]
    congr 1
    ring
  rw [mul_sub, mul_one, he, Complex.sin]
  rw [show ((Real.pi : ℂ) * x) * Complex.I = (Real.pi : ℂ) * Complex.I * x by ring]
  field_simp
  simp only [Complex.I_sq]
  ring

theorem norm_lateralVariable (x : ℂ) :
    ‖lateralVariable x‖ = Real.exp (2 * Real.pi * x.im) := by
  rw [lateralVariable, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem lateralVariable_ne_one {x : ℂ} (hx : x.im ≠ 0) : lateralVariable x ≠ 1 := by
  intro he
  have hn := congrArg norm he
  rw [norm_lateralVariable, norm_one, ← Real.exp_zero] at hn
  have h := Real.exp_injective hn
  exact hx (by nlinarith [Real.pi_pos])

/-- Reflection is used only as a local identity for the displaced bank. -/
theorem gamma_lateral_identity {x : ℂ} (hx : x.im ≠ 0) :
    Complex.Gamma x * Complex.exp ((Real.pi : ℂ) * Complex.I * x) =
      (2 * (Real.pi : ℂ) * Complex.I) * (Complex.Gamma (1 - x))⁻¹ *
        (1 - lateralVariable x)⁻¹ := by
  have hq : 1 - lateralVariable x ≠ 0 := sub_ne_zero.mpr (Ne.symm (lateralVariable_ne_one hx))
  have hs : Complex.sin ((Real.pi : ℂ) * x) ≠ 0 := by
    rw [sin_eq_lateralVariable]
    exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hq)
      (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hg : Complex.Gamma (1 - x) ≠ 0 := by
    have h := Complex.Gamma_mul_Gamma_one_sub x
    have hn : Complex.Gamma x * Complex.Gamma (1 - x) ≠ 0 := by
      rw [h]
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hs
    exact (mul_ne_zero_iff.mp hn).2
  have h := Complex.Gamma_mul_Gamma_one_sub x
  rw [sin_eq_lateralVariable] at h
  field_simp [hg, hq, Complex.exp_ne_zero, Complex.I_ne_zero] at h ⊢
  linear_combination h

/-- Exact lower-bank factorization for the exceptional Fourier label. -/
theorem kernel_eq_lateralKernel {r : ℕ} (half : ℕ) (hr : r = 2 * half)
    (b : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ) (n : ℕ) {x : ℂ} (hx : x.im ≠ 0) :
    kernel r b A z half n x = (2 * (Real.pi : ℂ) * Complex.I) ^ r *
      signedKernel (-1) r b A z 0 n x * ((1 - lateralVariable x)⁻¹) ^ r := by
  have he : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (half : ℤ) * x) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * x) ^ r := by
    rw [← Complex.exp_nat_mul]
    congr 1
    rw [hr]
    push_cast
    ring
  simp only [kernel, he, signedKernel, gammaArgument_neg_one, Int.neg_mul, one_mul, zpow_neg, zpow_natCast, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  have hg := congrArg (fun w : ℂ => w ^ r) (gamma_lateral_identity hx)
  simp only [mul_pow] at hg
  calc
    _ = (Complex.Gamma x ^ r * Complex.exp ((Real.pi : ℂ) * Complex.I * x) ^ r) *
        (∏ i, Complex.Gamma ((A i : ℂ) * n - x + 1)) *
        Complex.exp ((Real.log z : ℂ) * ((b : ℂ) * n - x)) := by ring
    _ = _ := by rw [hg]; ring

end ThisWork
