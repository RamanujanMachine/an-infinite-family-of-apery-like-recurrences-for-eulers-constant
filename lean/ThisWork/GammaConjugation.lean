module

public import ThisWork.Kernel
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! Conjugation symmetry of the Gamma logarithmic derivative. -/

@[expose] public section
namespace ThisWork.Analytic

open Complex
open scoped ComplexConjugate

theorem digamma_conj (x : ℂ) : Complex.digamma (conj x) = conj (Complex.digamma x) := by
  have he : (conj ∘ Complex.Gamma ∘ conj) = Complex.Gamma := by
    funext z
    simp [Function.comp_def, Complex.Gamma_conj]
  have hd : deriv Complex.Gamma (conj x) = conj (deriv Complex.Gamma x) := by
    have h := congrFun (deriv_conj_conj (f := Complex.Gamma)) (conj x)
    rw [he] at h
    simpa only [Function.comp_apply, Complex.conj_conj] using h
  simp only [Complex.digamma_def, logDeriv_apply, hd, Complex.Gamma_conj, map_div₀]

end ThisWork.Analytic
