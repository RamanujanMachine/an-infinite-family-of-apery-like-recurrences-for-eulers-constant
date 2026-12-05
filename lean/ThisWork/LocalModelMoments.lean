module

public import ThisWork.NormalizedLocalMoments
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Exact local moments for any regular model of the shared saddle phase. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric MeasureTheory
open scoped Topology OnePoint

noncomputable def quadraticHalfMoment (v : ℂ) (F : ℂ → ℂ) (σ : ℂ)
    (k : ℕ) (d cutoff : ℝ) : ℂ :=
  ∫ u in 0..cutoff, ((d : ℂ) * (v - 2 * ((u : ℂ) * (d : ℂ)))) *
    ((quadraticArc v ((u : ℂ) * (d : ℂ)) + σ) ^ k *
      F (quadraticArc v ((u : ℂ) * (d : ℂ)) + σ))

/-- For a real tangent, the common quadratic local curve is an ordinary
real window. This retains its exact Jacobian. -/
theorem quadraticHalfMoment_one_eq_real (F : ℂ → ℂ) (σ : ℝ) (k : ℕ) (d cutoff : ℝ)
    (hc : ContinuousOn (fun u : ℝ => (u : ℂ) ^ k * F u)
      ((fun t : ℝ => σ + t * d - (t * d) ^ 2) '' uIcc 0 cutoff)) :
    quadraticHalfMoment 1 F σ k d cutoff =
      ∫ u in σ..(σ + cutoff * d - (cutoff * d) ^ 2), (u : ℂ) ^ k * F u := by
  let f : ℝ → ℝ := fun t => σ + t * d - (t * d) ^ 2
  have hd (t : ℝ) : HasDerivAt f (d * (1 - 2 * (t * d))) t := by
    convert (((hasDerivAt_id t).mul_const d).const_add σ).sub
      (((hasDerivAt_id t).mul_const d).pow 2) using 1
    · funext x
      dsimp only [f, Pi.sub_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]
      ring
  have h := intervalIntegral.integral_deriv_smul_comp' (fun t _ => hd t)
    (show ContinuousOn (fun t : ℝ => d * (1 - 2 * (t * d))) (uIcc 0 cutoff) by fun_prop) hc
  convert h using 1
  · unfold quadraticHalfMoment
    apply intervalIntegral.integral_congr
    intro t _
    simp only [Function.comp_def, Complex.real_smul]
    have he : quadraticArc 1 ((t : ℂ) * (d : ℂ)) + (σ : ℂ) = (f t : ℂ) := by
      dsimp only [quadraticArc, f]
      push_cast
      ring
    rw [he]
    congr 1
    push_cast
    ring
  · simp only [f, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero]

namespace CompactSaddleFamily.LocalParabolicData

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} {j : ℤ} {ζ : ℂ} {δ : ℝ}
    {equation : ℕ → ℂ → OnePoint ℕ → ℂ}
    {S : CompactSaddleFamily r A z j ζ δ equation} {v : ℂ} (D : S.LocalParabolicData v)

noncomputable def modelMoment (F : ℂ → ℂ) (σ : ℂ) (k : ℕ) : ℂ :=
  quadraticHalfMoment v F σ k D.speed D.positive.cutoff -
    quadraticHalfMoment v F σ k (-D.speed) D.negative.cutoff

theorem modelMoment_eq_phase (R : ℝ) (k : ℕ) (q : OnePoint ℕ) (F : ℂ → ℂ)
    (hphase : ∀ t ∈ ball 0 (δ / 2),
      F (t + S.saddle (Analytic.parameterShift D.shift q)) =
        F (S.saddle (Analytic.parameterShift D.shift q)) *
          Complex.exp (-(R : ℂ) * S.phase t (Analytic.parameterShift D.shift q))) :
    D.modelMoment F (S.saddle (Analytic.parameterShift D.shift q)) k =
      F (S.saddle (Analytic.parameterShift D.shift q)) * D.localMoment R k q := by
  have hhalf (d cutoff : ℝ)
      (hball : ∀ u ∈ uIcc 0 cutoff, quadraticArc v ((u : ℂ) * (d : ℂ)) ∈ ball 0 (δ / 2)) :
      quadraticHalfMoment v F (S.saddle (Analytic.parameterShift D.shift q)) k d cutoff =
        F (S.saddle (Analytic.parameterShift D.shift q)) * D.halfMoment R k q d cutoff := by
    rw [quadraticHalfMoment, halfMoment, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [hphase _ (hball u hu)]
    dsimp only [momentAmplitude]
    ring
  simp only [modelMoment, localMoment, mul_sub]
  congr 1
  · exact hhalf _ _ (fun u hu => D.positive.inverseFamily.source_subset
      (D.positive.contour_in_source u
        (by simpa only [uIcc_of_le D.positive.cutoff_mem.1.le] using hu) q).1)
  · apply hhalf
    intro u hu
    simpa only [Complex.ofReal_neg] using D.negative.inverseFamily.source_subset
      (D.negative.contour_in_source u
        (by simpa only [uIcc_of_le D.negative.cutoff_mem.1.le] using hu) q).1

end CompactSaddleFamily.LocalParabolicData
end ThisWork
