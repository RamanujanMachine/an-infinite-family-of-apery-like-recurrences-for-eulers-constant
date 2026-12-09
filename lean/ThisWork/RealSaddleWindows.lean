module

public import ThisWork.LocalModelMoments

/-! The real tangent of the shared local construction gives a real saddle
window with two strictly positive, fixed endpoint displacements. -/

@[expose] public section
namespace ThisWork.CompactSaddleFamily.LocalParabolicData

open Set Filter Metric MeasureTheory
open scoped Topology OnePoint

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} {j : ℤ} {ζ : ℂ} {δ : ℝ}
    {equation : ℕ → ℂ → OnePoint ℕ → ℂ}
    {S : CompactSaddleFamily r A z j ζ δ equation} (D : S.LocalParabolicData 1 0)

noncomputable def realWindowLeft : ℝ :=
  D.speed * D.negative.cutoff

noncomputable def realWindowRight : ℝ :=
  D.speed * D.positive.cutoff

theorem realWindowLeft_pos : 0 < D.realWindowLeft :=
  mul_pos D.speed_pos D.negative.cutoff_mem.1

theorem realWindowRight_pos : 0 < D.realWindowRight :=
  mul_pos D.speed_pos D.positive.cutoff_mem.1

theorem realWindowLeft_lt_quarter : D.realWindowLeft < 1 / 4 := by
  have h := mul_le_mul D.speed_small D.negative.cutoff_mem.2.le D.negative.cutoff_mem.1.le
    (by norm_num : (0 : ℝ) ≤ 1 / 8)
  dsimp [realWindowLeft, sub_eq_add_neg]
  linarith

theorem realWindowRight_mem (q : OnePoint ℕ) :
    (D.realWindowRight : ℂ) + S.saddle (Analytic.parameterShift D.shift q) ∈ ball ζ δ := by
  have h := S.shifted_mem (D.positive.inverseFamily.source_subset
    (D.positive.contour_in_source D.positive.cutoff (by constructor <;> linarith [D.positive.cutoff_mem.1]) q).1)
    (Analytic.parameterShift D.shift q)
  simpa [quadraticArc, realWindowRight, mul_comm] using h

theorem modelMoment_eq_real_window (q : OnePoint ℕ) {σ : ℝ}
    (hσ : S.saddle (Analytic.parameterShift D.shift q) = (σ : ℂ))
    (hleft : ball ζ δ ⊆ {s : ℂ | s.re < 0}) (F : ℂ → ℂ) (k : ℕ)
    (hF : ContinuousOn (fun u : ℝ => (u : ℂ) ^ k * F u) (Iio 0)) :
    D.modelMoment F σ k = ∫ u in (σ - D.realWindowLeft)..(σ + D.realWindowRight),
      (u : ℂ) ^ k * F u := by
  let g : ℝ → ℂ := fun u => (u : ℂ) ^ k * F u
  have hhalf (d cutoff : ℝ) :
      quadraticHalfMoment 1 F σ k d cutoff 0 =
        ∫ u in σ..(σ + d * cutoff), g u := by
    have hs := intervalIntegral.smul_integral_comp_add_mul g d σ (a := 0) (b := cutoff)
    simp only [mul_zero, add_zero] at hs
    rw [← hs, Complex.real_smul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp [quadraticArc, g, add_comm, mul_comm]
  have hp := hhalf D.speed D.positive.cutoff
  have hm := hhalf (-D.speed) D.negative.cutoff
  change _ = ∫ u in σ..(σ + D.realWindowRight), g u at hp
  rw [show σ + -D.speed * D.negative.cutoff = σ - D.realWindowLeft by
    simp [realWindowLeft, sub_eq_add_neg]] at hm
  have hσneg : σ < 0 := by
    have h := hleft (ball_subset_ball (by linarith [S.radius_pos] : δ / 4 ≤ δ)
      (S.saddle_mem (Analytic.parameterShift D.shift q)))
    change (S.saddle (Analytic.parameterShift D.shift q)).re < 0 at h
    rw [hσ, Complex.ofReal_re] at h
    exact h
  have hright : σ + D.realWindowRight < 0 := by
    have hh := D.realWindowRight_mem q
    rw [hσ] at hh
    simpa [add_comm] using hleft hh
  have hi (a b : ℝ) (ha : a < 0) (hb : b < 0) : IntervalIntegrable g volume a b :=
    (hF.mono (fun u hu => lt_of_le_of_lt hu.2 (max_lt ha hb))).intervalIntegrable
  have hmid := intervalIntegral.integral_add_adjacent_intervals
    (hi (σ - D.realWindowLeft) σ (by linarith [D.realWindowLeft_pos]) hσneg)
    (hi σ (σ + D.realWindowRight) hσneg hright)
  rw [intervalIntegral.integral_symm (σ - D.realWindowLeft) σ] at hm
  dsimp only [modelMoment]
  linear_combination hp - hm + hmid

end ThisWork.CompactSaddleFamily.LocalParabolicData
