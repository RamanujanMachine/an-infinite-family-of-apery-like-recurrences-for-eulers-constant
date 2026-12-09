module

public import ThisWork.LateralReality
public import ThisWork.RealSaddleWindows
public import ThisWork.SaddleModel

/-! Constructed local data for the regular model at the negative-real saddle.
No growth estimate, contour equivalence, or moment limit is assumed as data. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric
open scoped Topology OnePoint

structure LateralLocalData (r : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ) where
  radius : ℝ
  disk_left : ball (-(saddleScale r A z : ℂ)) radius ⊆ {s : ℂ | s.re < 0}
  family : CompactSaddleFamily r A z (r / 2) (-(saddleScale r A z : ℂ)) radius
    (parameterEquation (-1) r A z 0)
  localData : family.LocalParabolicData 1 0

theorem exists_lateralLocalData {r : ℕ} (hr : 3 ≤ r) {A : Fin (r - 1) → ℝ} {z : ℝ}
    (hA : ∀ i, 0 < A i) (hz : 0 < z) : Nonempty (LateralLocalData r A z) := by
  have hc := saddleScale_pos hA hz
  have hslit : (-1 : ℂ) * (-(saddleScale r A z : ℂ)) ∈ Complex.slitPlane := by
    rw [neg_one_mul, neg_neg]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hc))
  obtain ⟨δ, _, hleft, ⟨S⟩⟩ := exists_compactSaddleFamily (label := r / 2) (U := {s : ℂ | s.re < 0})
    (Or.inr rfl : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1) hr hA z 0
    (by simpa using hslit) (lateralLimit_saddle (by omega) hA hz)
    (isOpen_lt Complex.continuous_re continuous_const) (by simpa using neg_neg_of_pos hc)
  have hpositive : 0 < (S.phaseCoefficients 0 ∞ * (1 : ℂ) ^ 2).re := by
    rw [S.phaseCoefficients_zero_limit (by simpa using hslit)]
    have he : -(r : ℂ) / (2 * (-(saddleScale r A z : ℂ))) =
        (((r : ℝ) / (2 * saddleScale r A z) : ℝ) : ℂ) := by push_cast; ring
    rw [he]
    simp only [one_pow, mul_one, Complex.ofReal_re]
    exact div_pos (Nat.cast_pos.mpr (by omega)) (mul_pos (by norm_num) hc)
  obtain ⟨D⟩ := S.exists_localParabolicData hpositive 0
  exact ⟨⟨δ, hleft, S, D⟩⟩

namespace LateralLocalData

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

noncomputable def saddleKernel (b n : ℕ) : ℂ :=
  D.localData.saddleKernel (signedKernel (-1) r b A z 0) n

noncomputable def realWindowMoment (b k n : ℕ) : ℂ :=
  ∫ t in ((D.localData.center n).re - D.localData.realWindowLeft)..((D.localData.center n).re + D.localData.realWindowRight),
    (t : ℂ) ^ k * signedKernel (-1) r b A z 0 (D.localData.index n) ((largeScale r (D.localData.index n) : ℂ) * (t : ℂ))

theorem center_re_neg (n : ℕ) : (D.localData.center n).re < 0 :=
  D.disk_left (ball_subset_ball (by linarith [D.family.radius_pos] : D.radius / 4 ≤ D.radius)
    (D.family.saddle_mem (n + D.localData.shift)))

theorem eventually_center_real : ∀ᶠ n : ℕ in atTop, D.localData.center n = ((D.localData.center n).re : ℂ) := by
  filter_upwards [(tendsto_add_atTop_nat D.localData.shift).eventually
    D.family.eventually_lateral_saddle_real] with n hn
  apply Complex.ext
  · simp
  · change (D.family.saddle (n + D.localData.shift)).im = 0
    exact hn

theorem saddleKernel_ne_zero (hA : ∀ i, 0 < A i) (b n : ℕ) : D.saddleKernel b n ≠ 0 := by
  apply lateralKernel_ne_zero_of_re_lt_one hA b z (D.localData.index n)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hR : 0 ≤ largeScale r (D.localData.index n) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  nlinarith [D.center_re_neg n]

end LateralLocalData
end ThisWork
