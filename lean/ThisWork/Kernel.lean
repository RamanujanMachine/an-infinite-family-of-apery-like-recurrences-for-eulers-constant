module

public import ThisWork.SignedGammaKernel

/-! Pole separation and analyticity of the actual arbitrary-rank kernels. -/

@[expose] public section
namespace ThisWork

open Set

def kernelDomain (r : ℕ) (A : Fin (r - 1) → ℝ) (n : ℕ) : Set ℂ :=
  {x | x ∈ Complex.slitPlane ∧ ∀ i, x.re < A i * n + 1}

theorem isOpen_kernelDomain (r : ℕ) (A : Fin (r - 1) → ℝ) (n : ℕ) :
    IsOpen (kernelDomain r A n) := by
  have h : IsOpen (Complex.slitPlane ∩ ⋂ i, {x : ℂ | x.re < A i * n + 1}) :=
    Complex.isOpen_slitPlane.inter (isOpen_iInter_of_finite
      (fun i => isOpen_lt Complex.continuous_re continuous_const))
  convert h using 1
  ext x
  simp [kernelDomain]

theorem upper_re_pos {r : ℕ} {A : Fin (r - 1) → ℝ} {n : ℕ} {x : ℂ}
    (hx : x ∈ kernelDomain r A n) (i : Fin (r - 1)) :
    0 < ((A i : ℂ) * n - x + 1).re := by
  have hi := hx.2 i
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.natCast_re, Complex.ofReal_im, Complex.natCast_im, mul_zero, sub_zero, Complex.one_re]
  linarith

theorem kernel_ne_zero {r : ℕ} {A : Fin (r - 1) → ℝ}
    (b : ℕ) (z : ℝ) (j : ℤ) (n : ℕ) {x : ℂ} (hx : x ∈ kernelDomain r A n) :
    kernel r b A z j n x ≠ 0 := by
  rw [kernel_eq_signedKernel]
  exact signedKernel_ne_zero b z j n (by simpa using hx.1) (upper_re_pos hx)

theorem differentiableAt_kernel {r : ℕ} {A : Fin (r - 1) → ℝ}
    (b : ℕ) (z : ℝ) (j : ℤ) (n : ℕ) {x : ℂ} (hx : x ∈ kernelDomain r A n) :
    DifferentiableAt ℂ (kernel r b A z j n) x := by
  rw [kernel_eq_signedKernel]
  exact differentiableAt_signedKernel b z j n (by simpa using hx.1) (upper_re_pos hx)



theorem logDeriv_kernel {r : ℕ} {A : Fin (r - 1) → ℝ}
    (b : ℕ) (z : ℝ) (j : ℤ) (n : ℕ) {x : ℂ} (hx : x ∈ kernelDomain r A n) :
    logDeriv (kernel r b A z j n) x =
      (r : ℂ) * Complex.digamma x - (∑ i, Complex.digamma ((A i : ℂ) * n - x + 1)) +
        2 * (Real.pi : ℂ) * Complex.I * j - (Real.log z : ℂ) := by
  rw [kernel_eq_signedKernel]
  simpa using logDeriv_signedKernel (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1)
    b z j n (by simpa using hx.1) (upper_re_pos hx)

theorem scaled_left_mem_kernelDomain {r : ℕ} {A : Fin (r - 1) → ℝ}
    (hA : ∀ i, 0 < A i) (n : ℕ) {R t y : ℝ} (hR : 0 < R) (ht : 0 < t) (hy : y ≠ 0) :
    (R : ℂ) * (-(t : ℂ) + (y : ℂ) * Complex.I) ∈ kernelDomain r A n := by
  refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inr (by
    simpa [Complex.mul_im] using mul_ne_zero hR.ne' hy)), ?_⟩
  intro i
  simp only [Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  nlinarith [hA i, mul_pos hR ht, Nat.cast_nonneg (α := ℝ) n]

end ThisWork
