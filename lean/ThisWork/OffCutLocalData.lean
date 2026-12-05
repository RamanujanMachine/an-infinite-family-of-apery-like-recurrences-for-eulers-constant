module

public import ThisWork.LocalWindowIdentity
public import ThisWork.SaddleModel
public import ThisWork.ParabolicCoordinates

/-! Proven local saddle data for every off-cut branch in arbitrary rank.
The construction has no assumed asymptotic expansion or moment limit. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric
open scoped Topology OnePoint

structure OffCutLocalData (r : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ) (j : ℤ) (θ : ℝ) where
  a : ℝ
  a_pos : 0 < a
  b : ℝ
  radius_eq : a ^ 2 + b ^ 2 = saddleScale r A z
  saddle_eq : parabolicPoint a b = (saddleScale r A z : ℂ) * Phase.rho θ
  radius : ℝ
  disk_slit : ball (parabolicPoint a b) radius ⊆ Complex.slitPlane
  family : CompactSaddleFamily r A z j (parabolicPoint a b) radius
  localData : family.LocalParabolicData (2 * Complex.I * ((a : ℂ) + (b : ℂ) * Complex.I))

theorem exists_offCutLocalData {r : ℕ} (hr : 3 ≤ r) {A : Fin (r - 1) → ℝ} {z θ : ℝ}
    (hA : ∀ i, 0 < A i) (hz : 0 < z) (j : ℤ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi)
    (hj : (r : ℝ) * θ = -2 * Real.pi * j) : Nonempty (OffCutLocalData r A z j θ) := by
  have hc := saddleScale_pos hA hz
  obtain ⟨a, ha, b, hscale, _, hpoint⟩ := exists_parabolic_coordinates hc hθ
  have hslit := parabolicPoint_mem_slitPlane ha b
  have hzero : signedLimit 1 r A z j (parabolicPoint a b) = 0 := by
    rw [limitingEquation_eq_phase (by omega : 0 < r) hA hz j hj (Complex.slitPlane_ne_zero hslit), hpoint]
    exact Phase.equation_saddle r hθ hc
  obtain ⟨d, _, hdslit, ⟨S⟩⟩ := exists_compactSaddleFamily (label := j)
    (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1) hr hA z j
    (by simpa using hslit) hzero Complex.isOpen_slitPlane hslit
  have hpositive : 0 < (S.phaseCoefficients 0 ∞ *
      (2 * Complex.I * ((a : ℂ) + (b : ℂ) * Complex.I)) ^ 2).re := by
    rw [S.parabolic_quadratic_coefficient ha]
    simpa using (mul_pos (by norm_num : (0 : ℝ) < 2) (Nat.cast_pos.mpr (show 0 < r by omega)))
  obtain ⟨D⟩ := S.exists_localParabolicData hpositive
  exact ⟨⟨a, ha, b, hscale, hpoint, d, hdslit, S, D⟩⟩

namespace OffCutLocalData

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z θ : ℝ} {j : ℤ} (D : OffCutLocalData r A z j θ)

theorem tangent_ne_zero : 2 * Complex.I * ((D.a : ℂ) + (D.b : ℂ) * Complex.I) ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.ne_zero_of_re_pos (by simpa using D.a_pos))

end OffCutLocalData
end ThisWork
