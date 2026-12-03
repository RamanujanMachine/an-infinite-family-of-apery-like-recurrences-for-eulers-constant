module

public import ThisWork.GrowthRates
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Exponential tilting turns a differentiable scalar growth rate into
concentration estimates for the positive reflected integral. -/

@[expose] public section
namespace ThisWork.Analytic

open Set Filter MeasureTheory
open scoped Topology

/-- Both small tilts have arbitrarily small excess over the tangent rate. -/
theorem exists_two_sided_tilt_gap {P : ℝ → ℝ} {c δ : ℝ}
    (hP : HasDerivAt P c 0) (hδ : 0 < δ) :
    ∃ t > 0, P t - P 0 - c * t < δ * t ∧
      P (-t) - P 0 + c * t < δ * t := by
  obtain ⟨d, hd, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hP.tendsto_slope_zero δ hδ
  let t := d / 2
  have ht : 0 < t := half_pos hd
  have hp := hb (x := t) (by simpa using ht.ne')
    (by simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht] using half_lt_self hd)
  have hm := hb (x := -t) (by simpa using neg_ne_zero.mpr ht.ne')
    (by simpa only [dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos ht] using half_lt_self hd)
  simp only [zero_add, smul_eq_mul, ← div_eq_inv_mul, Real.dist_eq] at hp hm
  refine ⟨t, ht, ?_, ?_⟩
  · have h := (abs_lt.mp hp).2
    have hdiv : (P t - P 0) / t < c + δ := by linarith
    have hmul := (div_lt_iff₀ ht).mp hdiv
    nlinarith
  · have h := (abs_lt.mp hm).1
    have hdiv : c - δ < (P (-t) - P 0) / (-t) := by linarith
    have hmul := (lt_div_iff_of_neg (neg_neg_of_pos ht)).mp hdiv
    nlinarith

/-- Polynomial amplitudes admit a global exponential envelope. -/
theorem shifted_pow_le_exp_mul {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ K > 0, ∀ u : ℝ, 0 ≤ u → (1 + u) ^ k ≤ K * Real.exp (a * u) := by
  let K := (k.factorial : ℝ) / a ^ k * Real.exp a
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro u hu
  have h := Real.pow_div_factorial_le_exp (a * (1 + u)) (by positivity) k
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial), mul_pow,
    show a * (1 + u) = a + a * u by ring, Real.exp_add] at h
  have hdiv : (1 + u) ^ k ≤ Real.exp a * Real.exp (a * u) * k.factorial / a ^ k :=
    (le_div_iff₀ (pow_pos ha k)).mpr (by nlinarith [h])
  convert hdiv using 1
  dsimp only [K]
  ring

/-- A locally small test with an exponential envelope is controlled by two tilts. -/
theorem test_le_two_tilts {V : Type*} [NormedAddCommGroup V]
    {R t c δ θ K ε : ℝ} {v : V} (hR : 1 ≤ R) (hθ : 0 < θ)
    (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hlocal : |t - c| < δ → ‖v‖ ≤ ε)
    (hglobal : ‖v‖ ≤ K * Real.exp (θ / 2 * |t - c|)) :
    ‖v‖ ≤ ε + K * Real.exp (-(θ * δ / 2) * R) *
      (Real.exp (θ * R * (t - c)) + Real.exp (-θ * R * (t - c))) := by
  by_cases hnear : |t - c| < δ
  · exact (hlocal hnear).trans (le_add_of_nonneg_right (by positivity))
  have hδ : δ ≤ |t - c| := le_of_not_gt hnear
  have habs : θ / 2 * |t - c| ≤ -(θ * δ / 2) * R + θ * R * |t - c| := by
    have h1 := mul_le_mul_of_nonneg_left hδ hθ.le
    have h2 := mul_le_mul_of_nonneg_left hR (show 0 ≤ θ / 2 * |t - c| by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ R by linarith)]
  have he : Real.exp (θ / 2 * |t - c|) ≤
      Real.exp (-(θ * δ / 2) * R) *
        (Real.exp (θ * R * (t - c)) + Real.exp (-θ * R * (t - c))) := by
    apply (Real.exp_le_exp.mpr habs).trans
    rw [Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rcases le_total c t with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      have heq : θ * R * -(t - c) = -θ * R * (t - c) := by ring
      rw [heq]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  exact hglobal.trans ((mul_le_mul_of_nonneg_left he hK).trans
    (by nlinarith))

/-- Growth estimates control exponentially tilted ratios as well as polynomial ones. -/
theorem exponential_ratio_tendsto
    {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {r : ℕ} (hr : 1 < r) {s : ℕ → ℝ} {a b η : ℝ}
    {v : ℕ → V} {w : ℕ → W}
    (hv : HasLogNormGrowth r s a v) (hw : HasLogNormGrowth r s b w)
    (hgap : a + η < b) :
    Tendsto (fun n => Real.exp (η * largeScale r n) * (‖v n‖ / ‖w n‖))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hv⟩ := hv
  obtain ⟨D, _, hw⟩ := hw
  have hlim := tendsto_nat_pow_mul_exp_gap hr (sub_pos.mpr hgap) (C + D) 0
  simp only [pow_zero, one_mul] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ hlim
  filter_upwards [hv, hw] with n hnV hnW
  have he : Real.exp (η * largeScale r n) * (‖v n‖ / ‖w n‖) =
      Real.exp (Real.log ‖v n‖ - Real.log ‖w n‖ + η * largeScale r n) := by
    rw [Real.exp_add, Real.exp_sub, Real.exp_log hnV.1, Real.exp_log hnW.1]
    ring
  rw [he]
  apply Real.exp_le_exp.mpr
  nlinarith [(abs_le.mp hnV.2).2, (abs_le.mp hnW.2).1]

/-- Integrating a two-tilt majorant also proves integrability of the test. -/
theorem integral_test_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Q A B : Ω → ℝ} {g : Ω → ℂ} {ε K : ℝ}
    (hQ : Integrable Q μ) (hA : Integrable A μ) (hB : Integrable B μ)
    (hg : AEStronglyMeasurable g μ) (hQ0 : ∀ᵐ x ∂μ, 0 ≤ Q x)
    (hb : ∀ᵐ x ∂μ, ‖g x‖ * Q x ≤ ε * Q x + K * (A x + B x)) :
    Integrable (fun x => ‖g x‖ * Q x) μ ∧
      (∫ x, ‖g x‖ * Q x ∂μ) ≤ ε * (∫ x, Q x ∂μ) +
        K * ((∫ x, A x ∂μ) + ∫ x, B x ∂μ) := by
  have hm : Integrable (fun x => ε * Q x + K * (A x + B x)) μ :=
    (hQ.const_mul ε).add ((hA.add hB).const_mul K)
  have hi : Integrable (fun x => ‖g x‖ * Q x) μ := hm.mono'
    (hg.norm.mul hQ.aestronglyMeasurable) (by
      filter_upwards [hb, hQ0] with x hx hqx
      simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hqx)] using hx)
  refine ⟨hi, (integral_mono_ae hi hm hb).trans_eq ?_⟩
  have hs : Integrable (fun x => A x + B x) μ := hA.add hB
  rw [integral_add (hQ.const_mul ε) (hs.const_mul K),
    integral_const_mul, integral_const_mul]
  congr 1
  exact congrArg (K * ·) (integral_add hA hB)

end ThisWork.Analytic
