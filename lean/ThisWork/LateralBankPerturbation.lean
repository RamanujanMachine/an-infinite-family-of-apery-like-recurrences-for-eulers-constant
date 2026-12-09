module

public import ThisWork.LateralBankMass
public import ThisWork.MesoscopicContour
public import ThisWork.ContourPerturbation

/-! Removing the periodic multiplier on the lower bank and estimating the
upper bank, using the proved absolute mass bound on the displaced contour. -/

@[expose] public section
namespace ThisWork.LateralLocalData

open Set Filter MeasureTheory
open scoped Topology

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

noncomputable def bankMultiplier (v u : ℝ) : ℂ :=
  ((1 - lateralVariable ((u : ℂ) + (v : ℂ) * Complex.I))⁻¹)^r

noncomputable def periodicBankMoment (b k n : ℕ) (v : ℝ) : ℂ :=
  ∫ u in Iic (1 / 2 : ℝ), D.bankIntegrand b k n v u * bankMultiplier (r := r) v u

theorem bankMultiplier_continuous {v : ℝ} (hv : v ≠ 0) :
    Continuous (bankMultiplier (r := r) v) := by
  apply Continuous.pow
  apply Continuous.inv₀
  · unfold lateralVariable
    fun_prop
  · intro u
    apply sub_ne_zero.mpr
    exact Ne.symm (lateralVariable_ne_one (by simpa using hv))

/-- The same absolute-mass argument transfers a multiplier tending to any
constant; the two banks specialize it to one and zero. -/
theorem normalized_periodic_bank_error (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) (v : ℕ → ℝ) (hv : ∀ᶠ n : ℕ in atTop, |v n| ≤ D.bankHeight n)
    {c : ℂ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (herr : ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, ‖bankMultiplier (r := r) (v n) u - c‖ ≤ ε n) :
    Tendsto (fun n => D.realNormalizer b n *
      (D.periodicBankMoment b k n (v n) - c * D.bankMoment b k n (v n))) atTop (𝓝 0) := by
  obtain ⟨B, _, hmass⟩ := D.uniform_normalized_bank_mass_bound hr hA hz b k
  apply squeeze_zero_norm' (a := fun n => B * ε n) ?_
    (by simpa only [mul_zero] using hε.const_mul B)
  filter_upwards [D.bankIntegrand_integrable hr hA hz b k, hmass, herr, hv] with n hni hm he hvn
  have hfi := hni (v n) hvn
  have hmi : AEStronglyMeasurable (bankMultiplier (r := r) (v n))
      (volume.restrict (Iic (1 / 2 : ℝ))) :=
    (show Measurable (bankMultiplier (r := r) (v n)) by unfold bankMultiplier lateralVariable; fun_prop).aestronglyMeasurable
  have hbound (u : ℝ) : ‖bankMultiplier (r := r) (v n) u‖ ≤ ε n + ‖c‖ := by
    have ht := norm_add_le (bankMultiplier (r := r) (v n) u - c) c
    rw [sub_add_cancel] at ht
    linarith [he u]
  have hi := Analytic.integral_multiplier_sub_const_le hfi
    (hfi.mul_bdd hmi (Eventually.of_forall hbound)) (Eventually.of_forall he)
  rw [norm_mul]
  calc
    _ ≤ ‖D.realNormalizer b n‖ * (ε n * D.bankMass b k n (v n)) :=
      mul_le_mul_of_nonneg_left hi (norm_nonneg _)
    _ = (‖D.realNormalizer b n‖ * D.bankMass b k n (v n)) * ε n := by ring
    _ ≤ B * ε n := mul_le_mul_of_nonneg_right (hm _ hvn) ((norm_nonneg _).trans (he 0))

theorem lower_periodic_bank_error (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) :
    Tendsto (fun n => D.realNormalizer b n *
      (D.periodicBankMoment b k n (-D.bankHeight n) - D.bankMoment b k n (-D.bankHeight n)))
      atTop (𝓝 0) := by
  have hε := ((mesoscopic_periodic_error (by omega : 1 < r)).comp D.localData.index_tendsto).const_mul (2 * (3 : ℝ)^r)
  simp only [mul_zero] at hε
  simpa only [one_mul] using D.normalized_periodic_bank_error hr hA hz b k
    (fun n => -D.bankHeight n) (Eventually.of_forall (fun n => by rw [abs_neg, abs_of_nonneg (D.bankHeight_nonneg n)]))
    (c := 1) hε (by
      filter_upwards [D.localData.index_tendsto.eventually (mesoscopic_lower_multiplier_error (by omega : 1 < r))]
        with n hn u
      simpa only [Function.comp_def, bankMultiplier, bankHeight, Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using hn u)

theorem upper_periodic_bank_vanish (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) :
    Tendsto (fun n => D.realNormalizer b n * D.periodicBankMoment b k n (D.bankHeight n))
      atTop (𝓝 0) := by
  have hε := (((mesoscopic_periodic_error (by omega : 1 < r)).comp D.localData.index_tendsto).const_mul 2).pow r
  simp only [mul_zero, zero_pow (by omega : r ≠ 0)] at hε
  simpa only [zero_mul, sub_zero] using D.normalized_periodic_bank_error hr hA hz b k D.bankHeight
    (Eventually.of_forall (fun n => by rw [abs_of_nonneg (D.bankHeight_nonneg n)])) (c := 0) hε (by
      filter_upwards [D.localData.index_tendsto.eventually (mesoscopic_upper_multiplier_bound (by omega : 1 < r))]
        with n hn u
      simpa only [Function.comp_def, bankMultiplier, bankHeight, sub_zero] using hn u)

end ThisWork.LateralLocalData
