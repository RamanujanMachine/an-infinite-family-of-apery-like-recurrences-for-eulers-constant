module

public import ThisWork.SaddleModel
public import ThisWork.SaddleVectorGrowth

/-! Common extraction of vector growth from a regular saddle model.
Contour reductions supply moments and a saddle-kernel estimate; all
normalization, reindexing, and polynomial comparisons are proved here. -/

@[expose] public section
namespace ThisWork.CompactSaddleFamily.LocalParabolicData

open Set Filter
open scoped Topology OnePoint

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} {j : ℤ} {ζ : ℂ} {δ : ℝ}
    {equation : ℕ → ℂ → OnePoint ℕ → ℂ}
    {S : CompactSaddleFamily r A z j ζ δ equation} {v curvature : ℂ} (D : S.LocalParabolicData v curvature)

theorem normalizer_inverse_growth (hr : 3 ≤ r) (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0)
    {K : ℕ → ℂ} (hK : ∀ᶠ n : ℕ in atTop, K n ≠ 0) (scale : ℕ → ℝ) (rate : ℝ)
    (hgrowth : ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      |Real.log ‖K n‖ - Real.log (scale (D.index n)) - rate * largeScale r (D.index n)| ≤
        C * (largeScale r (D.index n) * smallParameter r (D.index n))) :
    HasLogNormGrowth r scale rate (fun n => (D.normalizer c K (n - D.offset))⁻¹) := by
  let kernel : ℕ → ℂ := fun n => K (n - D.offset)
  have hkernel : HasLogNormGrowth r scale rate kernel := by
    obtain ⟨C, hC, hb⟩ := hgrowth
    refine ⟨C, hC, ?_⟩
    exact D.eventually_deindex (P := fun m n => 0 < ‖K n‖ ∧
      |Real.log ‖K n‖ - Real.log (scale m) - rate * largeScale r m| ≤
        C * (largeScale r m * smallParameter r m)) (by
      filter_upwards [hb, hK] with n hn hnK
      exact ⟨norm_pos_iff.mpr hnK, hn⟩)
  obtain ⟨C, hC, E, hE, hb⟩ := D.normalizer_polynomial_bounds (by omega) hv hc hK
  apply hkernel.of_polynomial_comparison hr hC hE 0 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  have hne := D.eventually_deindex (P := fun _ n => D.normalizer c K n ≠ 0)
    (D.eventually_normalizer_ne_zero (by omega) hv hc hK)
  filter_upwards [eventually_ge_atTop (N + D.offset), hne] with n hn hnN
  simp only [pow_zero, mul_one]
  have hi : D.index (n - D.offset) = n := by rw [D.index_eq_add_offset, Nat.sub_add_cancel (by omega)]
  have hb' := hN (n - D.offset) (by omega)
  rw [hi] at hb'
  have hnorm : 0 < ‖D.normalizer c K (n - D.offset)‖ := norm_pos_iff.mpr hnN
  constructor
  · rw [norm_inv, ← div_eq_mul_inv]
    exact (le_div_iff₀ hnorm).mpr (by simpa only [kernel, mul_comm] using hb'.1)
  · simpa only [kernel, pow_one] using hb'.2

theorem vector_growth (hr : 3 ≤ r) (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0)
    {K : ℕ → ℂ} (hK : ∀ᶠ n : ℕ in atTop, K n ≠ 0) (scale : ℕ → ℝ) (rate : ℝ)
    (hgrowth : ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      |Real.log ‖K n‖ - Real.log (scale (D.index n)) - rate * largeScale r (D.index n)| ≤
        C * (largeScale r (D.index n) * smallParameter r (D.index n)))
    (I : ℕ → Fin r → ℂ)
    (hmoments : ∀ k : Fin r, Tendsto (fun n => D.normalizer c K n *
      powerMomentTransform r (D.index n) (I (D.index n)) k) atTop (𝓝 (ζ^k.val))) :
    HasLogNormGrowth r scale rate I := by
  apply vector_growth_of_normalized_moments hr (D.normalizer_inverse_growth hr hv hc hK scale rate hgrowth) I ζ
  intro k
  simpa only [inv_inv] using D.tendsto_deindex (f := fun m n => D.normalizer c K n * powerMomentTransform r m (I m) k) (hmoments k)

end ThisWork.CompactSaddleFamily.LocalParabolicData
