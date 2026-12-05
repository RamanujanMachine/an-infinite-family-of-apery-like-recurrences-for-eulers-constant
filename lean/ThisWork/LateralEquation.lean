module

public import ThisWork.LateralKernel
public import ThisWork.SaddleEquation

/-! Logarithmic derivatives of the regular lateral model. These are local
identities for the common saddle construction, with no auxiliary real integral. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric
open scoped Topology

theorem upper_re_pos_of_re_lt_one {r : ℕ} {A : Fin (r - 1) → ℝ}
    (hA : ∀ i, 0 < A i) (n : ℕ) {x : ℂ} (hx : x.re < 1) (i : Fin (r - 1)) :
    0 < ((A i : ℂ) * n - x + 1).re := by
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.natCast_re, Complex.ofReal_im, Complex.natCast_im, mul_zero, sub_zero, Complex.one_re]
  nlinarith [hA i, Nat.cast_nonneg (α := ℝ) n]


theorem left_mem_signedKernelDomain {r : ℕ} {A : Fin (r - 1) → ℝ}
    (hA : ∀ i, 0 < A i) (n : ℕ) {x : ℂ} (hx : x.re < 1) :
    x ∈ signedKernelDomain (-1) r A n := by
  refine ⟨?_, upper_re_pos_of_re_lt_one hA n hx⟩
  rw [gammaArgument_neg_one]
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp only [Complex.sub_re, Complex.one_re]; linarith))

theorem logDeriv_lateralKernel_of_re_lt_one {r : ℕ} {A : Fin (r - 1) → ℝ}
    (hA : ∀ i, 0 < A i) (b : ℕ) (z : ℝ) (n : ℕ) {x : ℂ} (hx : x.re < 1) :
    logDeriv (signedKernel (-1) r b A z 0 n) x =
      (r : ℂ) * Complex.digamma (1 - x) -
        (∑ i, Complex.digamma ((A i : ℂ) * n - x + 1)) - (Real.log z : ℂ) := by
  have hd := left_mem_signedKernelDomain hA n hx
  simpa using logDeriv_signedKernel (Or.inr rfl : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1)
    b z 0 n hd.1 hd.2

theorem lateralKernel_ne_zero_of_re_lt_one {r : ℕ} {A : Fin (r - 1) → ℝ}
    (hA : ∀ i, 0 < A i) (b : ℕ) (z : ℝ) (n : ℕ) {x : ℂ} (hx : x.re < 1) :
    signedKernel (-1) r b A z 0 n x ≠ 0 := by
  have hd := left_mem_signedKernelDomain hA n hx
  exact signedKernel_ne_zero b z 0 n hd.1 hd.2

theorem differentiableAt_lateralKernel {r : ℕ} {A : Fin (r - 1) → ℝ}
    (hA : ∀ i, 0 < A i) (b : ℕ) (z : ℝ) (n : ℕ) {x : ℂ} (hx : x.re < 1) :
    DifferentiableAt ℂ (signedKernel (-1) r b A z 0 n) x := by
  have hd := left_mem_signedKernelDomain hA n hx
  exact differentiableAt_signedKernel b z 0 n hd.1 hd.2

theorem lateralLimit_saddle {r : ℕ} (hr : 0 < r) {A : Fin (r - 1) → ℝ}
    {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z) :
    signedLimit (-1) r A z 0 (-(saddleScale r A z : ℂ)) = 0 := by
  simp only [signedLimit, Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg, Int.cast_zero, mul_zero, add_zero, ← Complex.ofReal_log (saddleScale_pos hA hz).le]
  have h := log_saddleScale hr hA hz
  have hc := congrArg Complex.ofReal h
  push_cast at hc
  linear_combination hc

end ThisWork
