module

public import ThisWork.TiltConcentration

/-! A differentiable pressure localizes positive integral families. -/

@[expose] public section
namespace ThisWork.Analytic

open Set Filter MeasureTheory
open scoped Topology

/-- An exponentially bounded test vanishing near the pressure derivative
has vanishing normalized absolute integral. -/
theorem integral_test_tendsto_of_tilt_growth
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℕ} (hr : 3 ≤ r) {s : ℕ → ℝ} {P : ℝ → ℝ} {c : ℝ}
    (hP : HasDerivAt P c 0) (W : ℝ → ℕ → Ω → ℝ) (X : ℕ → Ω → ℝ)
    (hW : ∀ t n, Integrable (W t n) μ)
    (hW0 : ∀ t n, ∀ᵐ x ∂μ, 0 ≤ W t n x)
    (htilt : ∀ t, ∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂μ,
      W t n x = Real.exp (t * largeScale r n * X n x) * W 0 n x)
    (hgrowth : ∀ t, HasLogNormGrowth r s (P t) (fun n => ∫ x, W t n x ∂μ))
    (g : ℕ → Ω → ℂ) (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hlocal : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n : ℕ in atTop,
      ∀ᵐ x ∂μ, |X n x - c| < δ → ‖g n x‖ ≤ ε)
    (henvelope : ∀ a > 0, ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      ∀ᵐ x ∂μ, ‖g n x‖ ≤ K * Real.exp (a * |X n x - c|)) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun x => ‖g n x‖ * W 0 n x) μ) ∧
    Tendsto (fun n => (∫ x, ‖g n x‖ * W 0 n x ∂μ) / (∫ x, W 0 n x ∂μ))
      atTop (𝓝 0) := by
  let J (t : ℝ) (n : ℕ) := ∫ x, W t n x ∂μ
  have hJ (t : ℝ) (n : ℕ) : 0 ≤ J t n := integral_nonneg_of_ae (hW0 t n)
  have hJ0 : ∀ᶠ n : ℕ in atTop, 0 < J 0 n := by
    filter_upwards [(hgrowth 0).choose_spec.2] with n hn
    simpa only [J, Real.norm_eq_abs, abs_of_nonneg (hJ 0 n)] using hn.1
  have hestimate : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Integrable (fun x => ‖g n x‖ * W 0 n x) μ ∧
        (∫ x, ‖g n x‖ * W 0 n x ∂μ) / J 0 n < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hsmall⟩ := hlocal (ε / 2) (by positivity)
    obtain ⟨t, ht, hp, hm⟩ := exists_two_sided_tilt_gap hP (show 0 < δ / 4 by positivity)
    obtain ⟨K, hK, hbound⟩ := henvelope (t / 2) (by positivity)
    have hplus := exponential_ratio_tendsto (by omega : 1 < r) (hgrowth t) (hgrowth 0)
      (η := -(t * c + t * δ / 2)) (by nlinarith [mul_pos ht hδ])
    have hminus := exponential_ratio_tendsto (by omega : 1 < r) (hgrowth (-t)) (hgrowth 0)
      (η := t * c - t * δ / 2) (by nlinarith [mul_pos ht hδ])
    have hnorm (u : ℝ) (m : ℕ) : ‖(∫ x, W u m x ∂μ)‖ = J u m :=
      Real.norm_of_nonneg (hJ u m)
    simp_rw [hnorm] at hplus hminus
    have hlim : Tendsto (fun n => K *
        (Real.exp (-(t * c + t * δ / 2) * largeScale r n) * (J t n / J 0 n) +
          Real.exp ((t * c - t * δ / 2) * largeScale r n) * (J (-t) n / J 0 n)))
        atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (hplus.add hminus).const_mul K
    filter_upwards [hsmall, hbound, hJ0, htilt t, htilt (-t), hlim.eventually_lt_const (show 0 < ε / 2 by positivity),
      (largeScale_tendsto (by omega : 1 < r)).eventually (eventually_ge_atTop (1 : ℝ))]
      with n hnS hnB hnJ hnP hnM hnLim hnR
    let A (x : Ω) := Real.exp (-t * c * largeScale r n) * W t n x
    let B (x : Ω) := Real.exp (t * c * largeScale r n) * W (-t) n x
    have hmajor : ∀ᵐ x ∂μ, ‖g n x‖ * W 0 n x ≤
        (ε / 2) * W 0 n x + (K * Real.exp (-(t * δ / 2) * largeScale r n)) * (A x + B x) := by
      filter_upwards [hnS, hnB, hW0 0 n, hnP, hnM] with x hxS hxB hx0 hxP hxM
      have h := mul_le_mul_of_nonneg_right
        (test_le_two_tilts hnR ht hK.le (show 0 ≤ ε / 2 by positivity) hxS hxB) hx0
      have heP : A x = Real.exp (t * largeScale r n * (X n x - c)) * W 0 n x := by
        dsimp only [A]
        rw [hxP, ← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      have heM : B x = Real.exp (-t * largeScale r n * (X n x - c)) * W 0 n x := by
        dsimp only [B]
        rw [hxM, ← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [heP, heM]
      nlinarith [h]
    have hi := integral_test_bound (hW 0 n)
      ((hW t n).const_mul _) ((hW (-t) n).const_mul _) (hg n) (hW0 0 n) hmajor
    have hb := hi.2
    have hiA : (∫ x, A x ∂μ) = Real.exp (-t * c * largeScale r n) * J t n := integral_const_mul _ _
    have hiB : (∫ x, B x ∂μ) = Real.exp (t * c * largeScale r n) * J (-t) n := integral_const_mul _ _
    rw [hiA, hiB] at hb
    have hnorm := (div_le_div_iff_of_pos_right hnJ).mpr hb
    have he : ((ε / 2) * J 0 n + K * Real.exp (-(t * δ / 2) * largeScale r n) *
        (Real.exp (-t * c * largeScale r n) * J t n +
          Real.exp (t * c * largeScale r n) * J (-t) n)) / J 0 n =
        ε / 2 + K * (Real.exp (-(t * c + t * δ / 2) * largeScale r n) * (J t n / J 0 n) +
          Real.exp ((t * c - t * δ / 2) * largeScale r n) * (J (-t) n / J 0 n)) := by
      rw [show -(t * c + t * δ / 2) * largeScale r n =
        -(t * δ / 2) * largeScale r n + -t * c * largeScale r n by ring,
        show (t * c - t * δ / 2) * largeScale r n =
          -(t * δ / 2) * largeScale r n + t * c * largeScale r n by ring,
        Real.exp_add, Real.exp_add]
      field_simp
    refine ⟨hi.1, ?_⟩
    change _ ≤ ((ε / 2) * J 0 n + _) / J 0 n at hnorm
    rw [he] at hnorm
    linarith

  refine ⟨(hestimate 1 zero_lt_one).mono (fun _ hn => hn.1), tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le (div_nonneg
      (integral_nonneg_of_ae (by
        filter_upwards [hW0 0 n] with x hx
        exact mul_nonneg (norm_nonneg _) hx)) (hJ 0 n)))
  · intro ε hε
    exact (hestimate ε hε).mono (fun _ hn => hn.2)

end ThisWork.Analytic
