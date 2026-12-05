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
    {S : CompactSaddleFamily r A z j ζ δ equation} (D : S.LocalParabolicData 1)

noncomputable def realWindowLeft : ℝ :=
  D.speed * D.negative.cutoff + (D.speed * D.negative.cutoff) ^ 2

noncomputable def realWindowRight : ℝ :=
  D.speed * D.positive.cutoff - (D.speed * D.positive.cutoff) ^ 2

theorem realWindowLeft_pos : 0 < D.realWindowLeft := by
  dsimp only [realWindowLeft]
  nlinarith [mul_pos D.speed_pos D.negative.cutoff_mem.1, sq_nonneg (D.speed * D.negative.cutoff)]

theorem realWindowRight_pos : 0 < D.realWindowRight := by
  have hp : 0 < D.speed * D.positive.cutoff := mul_pos D.speed_pos D.positive.cutoff_mem.1
  have hs : D.speed * D.positive.cutoff < 1 := by
    nlinarith [mul_lt_mul_of_pos_left D.positive.cutoff_mem.2 D.speed_pos, D.speed_small]
  dsimp only [realWindowRight]
  nlinarith

theorem realWindowLeft_lt_quarter : D.realWindowLeft < 1 / 4 := by
  have hp : 0 < D.speed * D.negative.cutoff := mul_pos D.speed_pos D.negative.cutoff_mem.1
  have hs : D.speed * D.negative.cutoff ≤ 1 / 8 := by
    nlinarith [mul_lt_mul_of_pos_left D.negative.cutoff_mem.2 D.speed_pos, D.speed_small]
  dsimp only [realWindowLeft]
  nlinarith [mul_le_mul_of_nonneg_left hs hp.le]

theorem realWindowRight_mem (q : OnePoint ℕ) :
    (D.realWindowRight : ℂ) + S.saddle (Analytic.parameterShift D.shift q) ∈ ball ζ δ := by
  have h := S.shifted_mem (D.positive.inverseFamily.source_subset
    (D.positive.contour_in_source D.positive.cutoff (by constructor <;> linarith [D.positive.cutoff_mem.1]) q).1)
    (Analytic.parameterShift D.shift q)
  have he : quadraticArc 1 ((D.positive.cutoff : ℂ) * (D.speed : ℂ)) = (D.realWindowRight : ℂ) := by
    dsimp only [quadraticArc, realWindowRight]
    push_cast
    ring
  rwa [he] at h

theorem modelMoment_eq_real_window (q : OnePoint ℕ) {σ : ℝ}
    (hσ : S.saddle (Analytic.parameterShift D.shift q) = (σ : ℂ))
    (hleft : ball ζ δ ⊆ {s : ℂ | s.re < 0}) (F : ℂ → ℂ) (k : ℕ)
    (hF : ContinuousOn (fun u : ℝ => (u : ℂ) ^ k * F u) (Iio 0)) :
    D.modelMoment F σ k = ∫ u in (σ - D.realWindowLeft)..(σ + D.realWindowRight),
      (u : ℂ) ^ k * F u := by
  let g : ℝ → ℂ := fun u => (u : ℂ) ^ k * F u
  have hhalf (d cutoff : ℝ)
      (hball : ∀ u ∈ uIcc 0 cutoff, quadraticArc 1 ((u : ℂ) * (d : ℂ)) ∈ ball 0 (δ / 2)) :
      quadraticHalfMoment 1 F σ k d cutoff =
        ∫ u in σ..(σ + cutoff * d - (cutoff * d) ^ 2), g u := by
    apply quadraticHalfMoment_one_eq_real
    apply hF.mono
    rintro y ⟨t, ht, rfl⟩
    have he : quadraticArc 1 ((t : ℂ) * (d : ℂ)) + (σ : ℂ) =
        ((σ + t * d - (t * d) ^ 2 : ℝ) : ℂ) := by
      dsimp only [quadraticArc]
      push_cast
      ring
    have h := hleft (S.shifted_mem (hball t ht) (Analytic.parameterShift D.shift q))
    rw [hσ, he] at h
    exact h
  have hbp : ∀ u ∈ uIcc 0 D.positive.cutoff,
      quadraticArc 1 ((u : ℂ) * (D.speed : ℂ)) ∈ ball 0 (δ / 2) := by
    intro u hu
    exact D.positive.inverseFamily.source_subset (D.positive.contour_in_source u
      (by simpa only [uIcc_of_le D.positive.cutoff_mem.1.le] using hu) q).1
  have hbm : ∀ u ∈ uIcc 0 D.negative.cutoff,
      quadraticArc 1 ((u : ℂ) * ((-D.speed : ℝ) : ℂ)) ∈ ball 0 (δ / 2) := by
    intro u hu
    simpa only [Complex.ofReal_neg] using D.negative.inverseFamily.source_subset
      (D.negative.contour_in_source u
        (by simpa only [uIcc_of_le D.negative.cutoff_mem.1.le] using hu) q).1
  have hp := hhalf D.speed D.positive.cutoff hbp
  have hm := hhalf (-D.speed) D.negative.cutoff hbm
  have hep : σ + D.positive.cutoff * D.speed - (D.positive.cutoff * D.speed) ^ 2 =
      σ + D.realWindowRight := by dsimp only [realWindowRight]; ring
  have hem : σ + D.negative.cutoff * -D.speed - (D.negative.cutoff * -D.speed) ^ 2 =
      σ - D.realWindowLeft := by dsimp only [realWindowLeft]; ring
  rw [hep] at hp
  rw [hem] at hm
  have hσneg : σ < 0 := by
    have h := hleft (ball_subset_ball (by linarith [S.radius_pos] : δ / 4 ≤ δ)
      (S.saddle_mem (Analytic.parameterShift D.shift q)))
    change (S.saddle (Analytic.parameterShift D.shift q)).re < 0 at h
    rw [hσ, Complex.ofReal_re] at h
    exact h
  have hright : σ + D.realWindowRight < 0 := by
    have h : (quadraticArc 1 ((D.positive.cutoff : ℂ) * (D.speed : ℂ)) +
        S.saddle (Analytic.parameterShift D.shift q)).re < 0 :=
      hleft (S.shifted_mem (hbp _ right_mem_uIcc) (Analytic.parameterShift D.shift q))
    have he : quadraticArc 1 ((D.positive.cutoff : ℂ) * (D.speed : ℂ)) + (σ : ℂ) =
        ((σ + D.realWindowRight : ℝ) : ℂ) := by
      dsimp only [quadraticArc, realWindowRight]
      push_cast
      ring
    rw [hσ, he, Complex.ofReal_re] at h
    exact h
  have hi (a b : ℝ) (ha : a < 0) (hb : b < 0) : IntervalIntegrable g volume a b :=
    (hF.mono (fun u hu => lt_of_le_of_lt hu.2 (max_lt ha hb))).intervalIntegrable
  have hmid := intervalIntegral.integral_add_adjacent_intervals
    (hi (σ - D.realWindowLeft) σ (by linarith [D.realWindowLeft_pos]) hσneg)
    (hi σ (σ + D.realWindowRight) hσneg hright)
  rw [intervalIntegral.integral_symm (σ - D.realWindowLeft) σ] at hm
  dsimp only [modelMoment]
  linear_combination hp - hm + hmid

end ThisWork.CompactSaddleFamily.LocalParabolicData
