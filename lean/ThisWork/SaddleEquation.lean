module

public import ThisWork.Kernel
public import ThisWork.ImaginaryDigamma
public import ThisWork.Phase
public import ThisWork.AffineDigamma
public import ThisWork.SignedSaddleEquation

/-! The exact scaled logarithmic derivative and its limiting equation in
arbitrary rank, keeping the Meijer G argument explicit. -/

@[expose] public section
namespace ThisWork

open Filter
open scoped Topology

theorem limitingEquation_eq_phase {r : ℕ} (hr : 0 < r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (j : ℤ) {θ : ℝ} (hθ : (r : ℝ) * θ = -2 * Real.pi * j) {s : ℂ} (hs : s ≠ 0) :
    signedLimit 1 r A z j s = Phase.equation r θ (saddleScale r A z) s := by
  let c := saddleScale r A z
  have hc : 0 < c := saddleScale_pos hA hz
  have hlogc : (r : ℂ) * (Real.log c : ℂ) =
      (∑ i, (Real.log (A i) : ℂ)) + (Real.log z : ℂ) := by
    exact_mod_cast log_saddleScale hr hA hz
  have ht : (r : ℂ) * (θ : ℂ) * Complex.I = - (2 * (Real.pi : ℂ) * Complex.I * j) := by
    have he : (r : ℂ) * (θ : ℂ) = -2 * (Real.pi : ℂ) * j := by exact_mod_cast hθ
    rw [he]
    ring
  have hdiv : Complex.log (s / (c : ℂ)) = Complex.log s - (Real.log c : ℂ) := by
    rw [show s / (c : ℂ) = ((c⁻¹ : ℝ) : ℂ) * s by push_cast; ring,
      Complex.log_ofReal_mul (inv_pos.mpr hc) hs, Real.log_inv, Complex.ofReal_neg]
    ring
  simp only [signedLimit, Int.cast_one, one_mul]
  change (r : ℂ) * Complex.log s - (∑ i, (Real.log (A i) : ℂ)) +
      2 * (Real.pi : ℂ) * Complex.I * j - (Real.log z : ℂ) =
    (r : ℂ) * (Complex.log (s / (c : ℂ)) - (θ : ℂ) * Complex.I)
  rw [hdiv]
  linear_combination hlogc + ht

theorem exactSaddleEquation_eq_logDeriv {r : ℕ} {A : Fin (r - 1) → ℝ}
    (b : ℕ) (z : ℝ) (j : ℤ) (n : ℕ) {s : ℂ}
    (hs : (largeScale r n : ℂ) * s ∈ kernelDomain r A n) :
    signedSaddleEquation 1 r A z j n s =
      logDeriv (kernel r b A z j n) ((largeScale r n : ℂ) * s) := by
  simpa only [signedSaddleEquation, gammaArgument_one, gammaArgument_neg_one, gammaArgument_one] using (logDeriv_kernel b z j n hs).symm

theorem eventually_scaled_slit_in_kernelDomain {r : ℕ} (hr : 0 < r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℂ, s.re ≤ M → s ∈ Complex.slitPlane →
      (largeScale r n : ℂ) * s ∈ kernelDomain r A n := by
  filter_upwards [eventually_scaled_slit_in_signedKernelDomain
    (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1) hr hA M] with n hn s hs hregion
  have hx := hn s hs (by simpa using hregion)
  simpa [kernelDomain, signedKernelDomain, sub_add_eq_add_sub] using hx

theorem eventually_scaled_region_in_kernelDomain {r : ℕ} (hr : 0 < r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℂ, s.re ≤ M → κ ≤ s.re ∨ η ≤ |s.im| →
      (largeScale r n : ℂ) * s ∈ kernelDomain r A n := by
  filter_upwards [eventually_scaled_slit_in_kernelDomain hr hA M] with n hn s hs hregion
  apply hn s hs
  rw [Complex.mem_slitPlane_iff]
  exact hregion.elim (fun h => Or.inl (hκ.trans_le h))
    (fun h => Or.inr (abs_pos.mp (hη.trans_le h)))


end ThisWork
