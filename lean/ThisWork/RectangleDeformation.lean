module

public import ThisWork.ContourConvergenceTools

/-! Shared analytic tools for Mellin–Barnes contour integrals. -/

@[expose] public section
namespace ThisWork.Analytic

open Set Filter MeasureTheory
open scoped Topology

theorem rectangle_integral_identity {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) {a r A B : ℝ}
    (hrect : ∀ z : ℂ, z.re ∈ uIcc a r → z.im ∈ uIcc A B → z ∈ U) :
    (∫ u in a..r, f ((u : ℂ) + (A : ℂ) * Complex.I)) -
      (∫ u in a..r, f ((u : ℂ) + (B : ℂ) * Complex.I)) +
      (∫ v in A..B, Complex.I * f ((r : ℂ) + (v : ℂ) * Complex.I)) -
      (∫ v in A..B, Complex.I * f ((a : ℂ) + (v : ℂ) * Complex.I)) = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (A : ℂ) * Complex.I) ((r : ℂ) + (B : ℂ) * Complex.I)
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add,
    smul_eq_mul, ← intervalIntegral.integral_const_mul] at h
  exact h (hf.mono fun z hz => hrect z hz.1 hz.2)

theorem horizontal_tail_identity_of_rectangles {f : ℂ → ℂ} {r A B : ℝ}
    (hA : IntegrableOn (fun u : ℝ => f ((u : ℂ) + (A : ℂ) * Complex.I)) (Iic r))
    (hB : IntegrableOn (fun u : ℝ => f ((u : ℂ) + (B : ℂ) * Complex.I)) (Iic r))
    (hleft : Tendsto (fun T : ℝ => ∫ v in A..B,
      Complex.I * f (-(T : ℂ) + (v : ℂ) * Complex.I)) atTop (𝓝 0))
    (hrect : ∀ᶠ T : ℝ in atTop,
      (∫ u in -T..r, f ((u : ℂ) + (A : ℂ) * Complex.I)) -
        (∫ u in -T..r, f ((u : ℂ) + (B : ℂ) * Complex.I)) +
        (∫ v in A..B, Complex.I * f ((r : ℂ) + (v : ℂ) * Complex.I)) -
        (∫ v in A..B, Complex.I * f (-(T : ℂ) + (v : ℂ) * Complex.I)) = 0) :
    (∫ u in Iic r, f ((u : ℂ) + (A : ℂ) * Complex.I)) -
      (∫ u in Iic r, f ((u : ℂ) + (B : ℂ) * Complex.I)) +
      (∫ v in A..B, Complex.I * f ((r : ℂ) + (v : ℂ) * Complex.I)) = 0 := by
  have h := (((intervalIntegral_tendsto_integral_Iic r hA tendsto_neg_atTop_atBot).sub
    (intervalIntegral_tendsto_integral_Iic r hB tendsto_neg_atTop_atBot)).add_const
      (∫ v in A..B, Complex.I * f ((r : ℂ) + (v : ℂ) * Complex.I))).sub hleft
  simpa only [sub_zero] using tendsto_nhds_unique h (tendsto_const_nhds.congr' (hrect.mono fun _ hx => hx.symm))

/-- A holomorphic horizontal bank can be flattened when its remote vertical
edge has a uniform exponential majorant. The finite edge is retained. -/
theorem horizontal_tail_identity_of_exp_bound {f : ℂ → ℂ} {d A B : ℝ}
    (hf : DifferentiableOn ℂ f {x : ℂ | x.re < 1}) (hd : d < 1)
    (hA : IntegrableOn (fun u : ℝ => f ((u : ℂ) + (A : ℂ) * Complex.I)) (Iic d))
    (hB : IntegrableOn (fun u : ℝ => f ((u : ℂ) + (B : ℂ) * Complex.I)) (Iic d))
    (hb : ∃ M a : ℝ, ∀ u ≤ a, ∀ v ∈ uIcc A B,
      ‖f ((u : ℂ) + (v : ℂ) * Complex.I)‖ ≤ M * Real.exp u) :
    (∫ u in Iic d, f ((u : ℂ) + (A : ℂ) * Complex.I)) -
      (∫ u in Iic d, f ((u : ℂ) + (B : ℂ) * Complex.I)) +
      (∫ v in A..B, Complex.I * f ((d : ℂ) + (v : ℂ) * Complex.I)) = 0 := by
  obtain ⟨M, a, hb⟩ := hb
  apply horizontal_tail_identity_of_rectangles hA hB
  · apply squeeze_zero_norm' (a := fun T : ℝ => (M * Real.exp (-T)) * |B - A|)
    · filter_upwards [eventually_ge_atTop (-a)] with T hT
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro v hv
      rw [norm_mul, Complex.norm_I, one_mul]
      have he : -(T : ℂ) = ((-T : ℝ) : ℂ) := by simp
      rw [he]
      exact hb (-T) (by linarith) v (uIoc_subset_uIcc hv)
    · simpa only [mul_zero, zero_mul, Function.comp_def] using
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul M |>.mul_const |B - A|
  · filter_upwards [eventually_ge_atTop (-d)] with T hT
    simp only [← Complex.ofReal_neg]
    apply rectangle_integral_identity hf
    intro x hx _
    change x.re < 1
    have hTd : -T ≤ d := by linarith
    rw [uIcc_of_le hTd] at hx
    exact hx.2.trans_lt hd

theorem positive_height_strip {A B v : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hv : v ∈ uIcc A B) : 1 ≤ |v| ∧ |v| ≤ max A B := by
  have hv₁ : 1 ≤ v := (le_min hA hB).trans hv.1
  simpa only [abs_of_nonneg (show 0 ≤ v by linarith)] using And.intro hv₁ hv.2

theorem negative_height_strip {A B v : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hv : v ∈ uIcc (-A) (-B)) : 1 ≤ |v| ∧ |v| ≤ max A B := by
  have hn : -v ∈ uIcc A B := by
    rw [uIcc, mem_Icc, min_neg_neg, max_neg_neg] at hv
    exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
  simpa only [abs_neg] using positive_height_strip hA hB hn

end ThisWork.Analytic
