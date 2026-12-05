module

public import ThisWork.LateralEquation
public import ThisWork.GammaConjugation
public import ThisWork.SaddleReality

/-! Conjugation identifies the actual lateral saddle as real. -/

@[expose] public section
namespace ThisWork

open Filter
open scoped Topology OnePoint ComplexConjugate

theorem lateralEquation_conj (r : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ) (n : ℕ) (s : ℂ) :
    signedSaddleEquation (-1) r A z 0 n (conj s) = conj (signedSaddleEquation (-1) r A z 0 n s) := by
  simp [signedSaddleEquation, gammaArgument_neg_one, ← Analytic.digamma_conj]

namespace CompactSaddleFamily

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} {δ : ℝ}
    (S : CompactSaddleFamily r A z (r / 2) (-(saddleScale r A z : ℂ)) δ
      (parameterEquation (-1) r A z 0))

theorem eventually_lateral_saddle_real : ∀ᶠ n : ℕ in atTop, (S.saddle n).im = 0 := by
  apply S.eventually_saddle_real (by simp)
  intro n s
  change signedSaddleEquation (-1) r A z 0 (n + S.firstIndex) (conj s) =
    conj (signedSaddleEquation (-1) r A z 0 (n + S.firstIndex) s)
  exact lateralEquation_conj r A z (n + S.firstIndex) s

end CompactSaddleFamily
end ThisWork
