module

public import ThisWork.WindowRemainder

/-! Integrate a sharp bound on a saddle window and a coarse bound outside
it without discarding any part of the contour. -/

@[expose] public section
namespace ThisWork.Analytic

open Set Filter MeasureTheory

theorem integral_window_comparison {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S W U : Set X} {f p q : X → ℝ} {C D : ℝ}
    (hS : MeasurableSet S) (hW : MeasurableSet W) (hWS : W ⊆ S) (hSU : S ⊆ U)
    (hf : IntegrableOn f S μ) (hp : IntegrableOn p U μ) (hq : IntegrableOn q U μ)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hnear : ∀ x ∈ W, f x ≤ C * p x)
    (hfar : ∀ x ∈ S \ W, f x ≤ D * (p x + q x)) :
    (∫ x in S, f x ∂μ) ≤ C * (∫ x in U, p x ∂μ) +
      D * ((∫ x in U, Wᶜ.indicator p x ∂μ) + ∫ x in U, Wᶜ.indicator q x ∂μ) := by
  have hWU : W ⊆ U := hWS.trans hSU
  have hpW := hp.mono_set hWU
  have hnearI := setIntegral_mono_on (hf.mono_set hWS) (hpW.const_mul C) hW hnear
  rw [integral_const_mul] at hnearI
  have hnearM : (∫ x in W, p x ∂μ) ≤ ∫ x in U, p x ∂μ :=
    setIntegral_mono_set hp (Eventually.of_forall hp0) (Eventually.of_forall (fun x hx => hWU hx))
  have hnearF := hnearI.trans (mul_le_mul_of_nonneg_left hnearM hC)
  have hdiff : S \ W ⊆ U \ W := fun x hx => ⟨hSU hx.1, hx.2⟩
  have hpSW : IntegrableOn p (S \ W) μ := hp.mono_set (sdiff_subset.trans hSU)
  have hqSW : IntegrableOn q (S \ W) μ := hq.mono_set (sdiff_subset.trans hSU)
  have hfarI := setIntegral_mono_on (hf.mono_set sdiff_subset) ((hpSW.add hqSW).const_mul D)
    (hS.diff hW) hfar
  rw [integral_const_mul] at hfarI
  simp only [Pi.add_apply] at hfarI
  rw [integral_add hpSW hqSW] at hfarI
  have hpM : (∫ x in S \ W, p x ∂μ) ≤ ∫ x in U \ W, p x ∂μ :=
    setIntegral_mono_set (hp.mono_set sdiff_subset) (Eventually.of_forall hp0) (Eventually.of_forall (fun x hx => hdiff hx))
  have hqM : (∫ x in S \ W, q x ∂μ) ≤ ∫ x in U \ W, q x ∂μ :=
    setIntegral_mono_set (hq.mono_set sdiff_subset) (Eventually.of_forall hq0) (Eventually.of_forall (fun x hx => hdiff hx))
  have hfarF := hfarI.trans (mul_le_mul_of_nonneg_left (add_le_add hpM hqM) hD)
  have he := setIntegral_sdiff hW hf hWS
  rw [setIntegral_indicator hW.compl, setIntegral_indicator hW.compl]
  simp only [Set.sdiff_eq] at hfarF he
  linarith

end ThisWork.Analytic
