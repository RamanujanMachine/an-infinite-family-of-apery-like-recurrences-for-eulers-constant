module

public import ThisWork.NormalizedLocalMoments
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Exact local moments for any regular model of the shared saddle phase. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric MeasureTheory
open scoped Topology OnePoint

noncomputable def quadraticHalfMoment (v : ℂ) (F : ℂ → ℂ) (σ : ℂ)
    (k : ℕ) (d cutoff : ℝ) (c : ℂ := 1) : ℂ :=
  ∫ u in 0..cutoff, ((d : ℂ) * (v - c * (2 * ((u : ℂ) * (d : ℂ))))) *
    ((quadraticArc v ((u : ℂ) * (d : ℂ)) c + σ) ^ k *
      F (quadraticArc v ((u : ℂ) * (d : ℂ)) c + σ))

namespace CompactSaddleFamily.LocalParabolicData

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} {j : ℤ} {ζ : ℂ} {δ : ℝ}
    {equation : ℕ → ℂ → OnePoint ℕ → ℂ}
    {S : CompactSaddleFamily r A z j ζ δ equation} {v c : ℂ} (D : S.LocalParabolicData v c)

noncomputable def modelMoment (F : ℂ → ℂ) (σ : ℂ) (k : ℕ) : ℂ :=
  quadraticHalfMoment v F σ k D.speed D.positive.cutoff c -
    quadraticHalfMoment v F σ k (-D.speed) D.negative.cutoff c

theorem modelMoment_eq_phase (R : ℝ) (k : ℕ) (q : OnePoint ℕ) (F : ℂ → ℂ)
    (hphase : ∀ t ∈ ball 0 (δ / 2),
      F (t + S.saddle (Analytic.parameterShift D.shift q)) =
        F (S.saddle (Analytic.parameterShift D.shift q)) *
          Complex.exp (-(R : ℂ) * S.phase t (Analytic.parameterShift D.shift q))) :
    D.modelMoment F (S.saddle (Analytic.parameterShift D.shift q)) k =
      F (S.saddle (Analytic.parameterShift D.shift q)) * D.localMoment R k q := by
  have hhalf (d cutoff : ℝ)
      (hball : ∀ u ∈ uIcc 0 cutoff, quadraticArc v ((u : ℂ) * (d : ℂ)) c ∈ ball 0 (δ / 2)) :
      quadraticHalfMoment v F (S.saddle (Analytic.parameterShift D.shift q)) k d cutoff c =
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
