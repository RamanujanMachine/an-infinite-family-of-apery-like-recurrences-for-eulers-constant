module

public import ThisWork.SaddleNoncancellation
public import ThisWork.CanonicalIndependence
public import ThisWork.QuantitativeSeparation

/-! Strong recessiveness relative to every fixed combination supported on
the nonrecessive original branches. -/

@[expose] public section
namespace ThisWork

open Set Filter Asymptotics
open scoped Topology

theorem branch_combination_separationBound {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b : ℕ) (a : Fin r → ℂ) (ha : a ≠ 0)
    (hsupport : ∀ i, branchLabel r i = 0 → a i = 0) :
    HasSeparationBound r (separationRate r A z) (branchIntegral r b A z 0)
      (fun n => ∑ i, a i • branchIntegral r b A z (branchLabel r i) n) := by
  classical
  obtain ⟨j, haj⟩ := Function.ne_iff.mp ha
  have hj0 : branchLabel r j ≠ 0 := fun he => haj (hsupport j he)
  have hθ := branchAngle_mem_halfOpen (by omega : 0 < r) j
  have hcos := rho_re_le_cos_of_fourier_label hr ⟨hθ.1, hθ.2.le⟩
    (branchAngle_relation (by omega : 0 < r) j) hj0
  have hc : 0 < (r : ℝ) * saddleScale r A z :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (saddleScale_pos hA hz)
  have hgap : separationRate r A z ≤
      -(r : ℝ) * saddleScale r A z * (Phase.rho (branchAngle r j)).re -
        (-(r : ℝ) * saddleScale r A z) := by
    dsimp only [separationRate]
    nlinarith [mul_le_mul_of_nonneg_left hcos hc.le]
  obtain ⟨K, hK, hb⟩ := canonical_noncancellation hr hA hz b
  exact (quantitative_separation_of_coefficient_bound hr
    (recessive_hasLogNormGrowth hr hA hz b) (branch_hasLogNormGrowth hr hA hz b j)
    (norm_pos_iff.mpr haj) hK (3 * (r - 1))
    (hb.mono (fun _ hn => hn a j))).weaken hgap

theorem branch_combination_stronglyRecessive {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b : ℕ) (a : Fin r → ℂ) (ha : a ≠ 0)
    (hsupport : ∀ i, branchLabel r i = 0 → a i = 0) :
    (∀ᶠ n : ℕ in atTop, (∑ i, a i • branchIntegral r b A z (branchLabel r i) n) ≠ 0) ∧
      ∀ N : ℕ, Tendsto (fun n : ℕ => (n : ℝ) ^ N *
        (‖branchIntegral r b A z 0 n‖ /
          ‖∑ i, a i • branchIntegral r b A z (branchLabel r i) n‖)) atTop (𝓝 0) := by
  exact (branch_combination_separationBound hr hA hz b a ha hsupport).stronglyRecessive
    (by omega) (separationRate_pos hr hA hz)

end ThisWork
