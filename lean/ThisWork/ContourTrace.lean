module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import ThisWork.ComplexLogTools

/-! Shared analytic tools for Mellin–Barnes contour integrals. -/

@[expose] public section
namespace ThisWork.Analytic

open Set Filter Metric
open scoped Topology

/-- Lower horizontal ray, right vertical edge, and upper horizontal ray. -/
def hankelTrace (right height : ℝ) : Set ℂ :=
  {s | ∃ x ≤ right, s = (x : ℂ) + (-height : ℝ) * Complex.I} ∪
  {s | ∃ y ∈ Icc (-height) height, s = (right : ℂ) + (y : ℂ) * Complex.I} ∪
  {s | ∃ x ≤ right, s = (x : ℂ) + (height : ℂ) * Complex.I}


end ThisWork.Analytic
