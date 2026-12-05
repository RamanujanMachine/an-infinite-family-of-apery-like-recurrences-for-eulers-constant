module

public import ThisWork.ExponentialIntegralTools

/-! A finite-window bound and a far exponential tail control the complete
remainder of a saddle window. Integrability is part of the conclusion. -/

@[expose] public section
namespace ThisWork.Analytic

open Set Filter Metric MeasureTheory
open scoped Topology

theorem integral_Iic_le_window_tail {f : ℝ → ℝ} {a d M : ℝ} (had : a ≤ d)
    (hf : IntegrableOn f (Iic d)) (hwindow : ∀ x ∈ Icc a d, f x ≤ M)
    (htail : ∀ x ≤ a, f x ≤ M * Real.exp (x - a)) :
    (∫ x in Iic d, f x) ≤ M * (1 + d - a) := by
  have hleft := hf.mono_set (Iic_subset_Iic.mpr had)
  have hg : IntegrableOn (fun x : ℝ => (M * Real.exp (-a)) * Real.exp x) (Iic a) :=
    (integrableOn_exp_Iic a).const_mul _
  have hb := setIntegral_mono_on hleft hg measurableSet_Iic (fun x hx => by
    convert htail x hx using 1
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  rw [integral_const_mul, integral_exp_Iic, mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, mul_one] at hb
  have hint : IntervalIntegrable f volume a d := by
    apply IntegrableOn.intervalIntegrable
    exact hf.mono_set (by rw [uIcc_of_le had]; exact Icc_subset_Iic_self)
  have hw := intervalIntegral.integral_mono_on had hint (intervalIntegrable_const (c := M)) hwindow
  rw [intervalIntegral.integral_const, smul_eq_mul] at hw
  have hid := intervalIntegral.integral_Iic_sub_Iic hleft hf
  nlinarith

theorem norm_integral_Iic_sub_window_le {f : ℝ → ℂ} {a l u d M : ℝ}
    (hal : a ≤ l) (hlu : l ≤ u) (hud : u ≤ d) (hM : 0 ≤ M)
    (hc : ContinuousOn f (Iic d))
    (hwindow : ∀ x ∈ Icc a d, x ∉ Ioc l u → ‖f x‖ ≤ M)
    (htail : ∀ x ≤ a, ‖f x‖ ≤ M * Real.exp (x - a)) :
    IntegrableOn f (Iic d) ∧
      ‖(∫ x in Iic d, f x) - ∫ x in l..u, f x‖ ≤ M * (1 + d - a) ∧
      (∫ x in Iic d, (Ioc l u)ᶜ.indicator (fun x => ‖f x‖) x) ≤ M * (1 + d - a) := by
  have had : a ≤ d := hal.trans (hlu.trans hud)
  have hg : IntegrableOn (fun x : ℝ => (M * Real.exp (-a)) * Real.exp x) (Iic a) :=
    (integrableOn_exp_Iic a).const_mul _
  have hfa : IntegrableOn f (Iic a) := hg.mono'
    ((hc.mono (Iic_subset_Iic.mpr had)).aestronglyMeasurable measurableSet_Iic)
    ((ae_restrict_mem measurableSet_Iic).mono fun x hx => by
      convert htail x hx using 1
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring)
  have hfd : IntegrableOn f (Icc a d) := (hc.mono Icc_subset_Iic_self).integrableOn_Icc
  have hf : IntegrableOn f (Iic d) := (hfa.union hfd).mono_set Iic_subset_Iic_union_Icc
  let g : ℝ → ℝ := (Ioc l u)ᶜ.indicator (fun x => ‖f x‖)
  have hgint : IntegrableOn g (Iic d) := hf.norm.indicator measurableSet_Ioc.compl
  have hgle (x : ℝ) : g x ≤ ‖f x‖ := by
    dsimp only [g, Set.indicator]
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  have hb := integral_Iic_le_window_tail had hgint (M := M)
    (fun x hx => by
      by_cases h : x ∈ Ioc l u
      · simpa only [g, Set.indicator_of_notMem (show x ∉ (Ioc l u)ᶜ from not_not.mpr h)] using hM
      · exact (hgle x).trans (hwindow x hx h))
    (fun x hx => (hgle x).trans (htail x hx))
  have hsub : Ioc l u ⊆ Iic d := fun x hx => hx.2.trans hud
  refine ⟨hf, ?_, hb⟩
  rw [intervalIntegral.integral_of_le hlu, ← setIntegral_sdiff measurableSet_Ioc hf hsub]
  calc
    _ ≤ ∫ x in Iic d \ Ioc l u, ‖f x‖ := norm_integral_le_integral_norm _
    _ = ∫ x in Iic d, g x := by rw [setIntegral_indicator measurableSet_Ioc.compl]; rfl
    _ ≤ _ := hb

end ThisWork.Analytic
