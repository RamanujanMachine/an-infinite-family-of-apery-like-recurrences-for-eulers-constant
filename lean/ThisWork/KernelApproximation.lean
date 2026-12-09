module

public import ThisWork.LocalPhase
public import ThisWork.LogNorm

/-! Integrating quantitative saddle-equation errors along curved contours. -/

@[expose] public section
namespace ThisWork

open Set

noncomputable def signedKernelPhaseError (chart : ℤ) (r b : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ)
    (j : ℤ) (n : ℕ) (s : ℂ) : ℝ :=
  Real.log ‖signedKernel chart r b A z j n ((largeScale r n : ℂ) * s)‖ -
    largeScale r n * (signedPhase chart r A z j s).re

theorem hasDerivAt_signedKernelPhaseError_comp {chart : ℤ} (hchart : chart = 1 ∨ chart = -1) {r b : ℕ} {A : Fin (r - 1) → ℝ}
    {z : ℝ} {j : ℤ} {n : ℕ} {γ : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hγ : HasDerivAt γ v t) (hslit : (chart : ℂ) * γ t ∈ Complex.slitPlane)
    (hdom : (largeScale r n : ℂ) * γ t ∈ signedKernelDomain chart r A n) :
    HasDerivAt (fun u => signedKernelPhaseError chart r b A z j n (γ u))
      (largeScale r n * (v * (signedSaddleEquation chart r A z j n (γ t) -
        signedLimit chart r A z j (γ t))).re) t := by
  have hf : DifferentiableOn ℂ (signedKernel chart r b A z j n) (signedKernelDomain chart r A n) :=
    fun x hx => (differentiableAt_signedKernel b z j n hx.1 hx.2).differentiableWithinAt
  have hK := Analytic.hasDerivAt_log_norm_comp (isOpen_signedKernelDomain chart r A n) hf
    (fun x hx => signedKernel_ne_zero b z j n hx.1 hx.2) (hγ.const_mul (largeScale r n : ℂ)) hdom
  have hφ := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (Neuschel.hasDerivAt_primitive_comp (hasDerivAt_signedPhase chart r A z j hslit) hγ)).const_mul
      (largeScale r n)
  convert hK.sub hφ using 1
  · rfl
  · rw [← signedSaddleEquation_eq_logDeriv hchart b z j n hdom]
    simp only [Complex.reCLM_apply, mul_sub, Complex.sub_re, mul_assoc,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The tangent may vary along the curve. This includes the parabolic arcs,
as well as the straight segments used in the rank-three development. -/
theorem signedKernelPhaseError_curve_bound {chart : ℤ} (hchart : chart = 1 ∨ chart = -1) {r b : ℕ} {A : Fin (r - 1) → ℝ}
    {z : ℝ} {j : ℤ} {n : ℕ} (hn : 0 < n)
    {γ v : ℝ → ℂ} {a auxB ε L : ℝ}
    (hγ : ∀ t ∈ uIcc a auxB, HasDerivAt γ (v t) t)
    (hv : ∀ t ∈ uIcc a auxB, ‖v t‖ ≤ L)
    (hslit : ∀ t ∈ uIcc a auxB, (chart : ℂ) * γ t ∈ Complex.slitPlane)
    (hdom : ∀ t ∈ uIcc a auxB, (largeScale r n : ℂ) * γ t ∈ signedKernelDomain chart r A n)
    (herr : ∀ t ∈ uIcc a auxB,
      ‖signedSaddleEquation chart r A z j n (γ t) - signedLimit chart r A z j (γ t)‖ ≤ ε) :
    |signedKernelPhaseError chart r b A z j n (γ auxB) - signedKernelPhaseError chart r b A z j n (γ a)| ≤
      largeScale r n * L * ε * |auxB - a| := by
  have hR : 0 < largeScale r n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hb (t : ℝ) (ht : t ∈ uIcc a auxB) :
      ‖largeScale r n * (v t * (signedSaddleEquation chart r A z j n (γ t) -
        signedLimit chart r A z j (γ t))).re‖ ≤ largeScale r n * L * ε := by
    calc
      _ = largeScale r n * |(v t * (signedSaddleEquation chart r A z j n (γ t) -
          signedLimit chart r A z j (γ t))).re| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hR]
      _ ≤ largeScale r n * ‖v t * (signedSaddleEquation chart r A z j n (γ t) -
          signedLimit chart r A z j (γ t))‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hR.le
      _ = largeScale r n * (‖v t‖ * ‖signedSaddleEquation chart r A z j n (γ t) -
          signedLimit chart r A z j (γ t)‖) := by rw [norm_mul]
      _ ≤ largeScale r n * (L * ε) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hv t ht) (herr t ht) (norm_nonneg _) ((norm_nonneg _).trans (hv t ht))) hR.le
      _ = _ := by ring
  have h := (convex_uIcc a auxB).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hasDerivAt_signedKernelPhaseError_comp hchart (b := b) (hγ t ht) (hslit t ht)
      (hdom t ht)).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using h

noncomputable def kernelPhaseError (r b : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ)
    (j : ℤ) (n : ℕ) (s : ℂ) : ℝ :=
  Real.log ‖kernel r b A z j n ((largeScale r n : ℂ) * s)‖ -
    largeScale r n * (signedPhase 1 r A z j s).re

theorem hasDerivAt_kernelPhaseError_comp {r b : ℕ} {A : Fin (r - 1) → ℝ}
    {z : ℝ} {j : ℤ} {n : ℕ} {γ : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hγ : HasDerivAt γ v t) (hslit : γ t ∈ Complex.slitPlane)
    (hdom : (largeScale r n : ℂ) * γ t ∈ kernelDomain r A n) :
    HasDerivAt (fun u => kernelPhaseError r b A z j n (γ u))
      (largeScale r n * (v * (signedSaddleEquation 1 r A z j n (γ t) -
        signedLimit 1 r A z j (γ t))).re) t := by
  simpa only [signedKernelPhaseError, kernelPhaseError, ← kernel_eq_signedKernel] using
    hasDerivAt_signedKernelPhaseError_comp (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1)
      (b := b) (z := z) (j := j) hγ (by simpa using hslit)
      (show (largeScale r n : ℂ) * γ t ∈ signedKernelDomain 1 r A n from
        ⟨by simpa using hdom.1, upper_re_pos hdom⟩)

/-- The tangent may vary along the curve. This includes the parabolic arcs,
as well as the straight segments used in the rank-three development. -/
theorem kernelPhaseError_curve_bound {r b : ℕ} {A : Fin (r - 1) → ℝ}
    {z : ℝ} {j : ℤ} {n : ℕ} (hn : 0 < n)
    {γ v : ℝ → ℂ} {a auxB ε L : ℝ}
    (hγ : ∀ t ∈ uIcc a auxB, HasDerivAt γ (v t) t)
    (hv : ∀ t ∈ uIcc a auxB, ‖v t‖ ≤ L)
    (hslit : ∀ t ∈ uIcc a auxB, γ t ∈ Complex.slitPlane)
    (hdom : ∀ t ∈ uIcc a auxB, (largeScale r n : ℂ) * γ t ∈ kernelDomain r A n)
    (herr : ∀ t ∈ uIcc a auxB,
      ‖signedSaddleEquation 1 r A z j n (γ t) - signedLimit 1 r A z j (γ t)‖ ≤ ε) :
    |kernelPhaseError r b A z j n (γ auxB) - kernelPhaseError r b A z j n (γ a)| ≤
      largeScale r n * L * ε * |auxB - a| := by
  simpa only [signedKernelPhaseError, kernelPhaseError, ← kernel_eq_signedKernel] using
    signedKernelPhaseError_curve_bound (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1)
      (b := b) hn hγ hv (fun t ht => by simpa using hslit t ht)
      (fun t ht => ⟨by simpa using (hdom t ht).1, upper_re_pos (hdom t ht)⟩) herr

theorem limitingPhase_eq_phase {r : ℕ} (hr : 0 < r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (j : ℤ) {θ : ℝ} (hj : (r : ℝ) * θ = -2 * Real.pi * j) {s : ℂ} (hs : s ≠ 0) :
    signedPhase 1 r A z j s = Phase.phase r θ (saddleScale r A z) s := by
  unfold signedPhase Phase.phase
  rw [limitingEquation_eq_phase hr hA hz j hj hs]


end ThisWork
