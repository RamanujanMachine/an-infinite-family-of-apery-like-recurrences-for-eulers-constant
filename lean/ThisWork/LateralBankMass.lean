module

public import ThisWork.LateralBankComparison
public import ThisWork.LateralFullBankBounds
public import ThisWork.LateralExponentialErrors

/-! Absolute mass of the whole displaced bank, derived independently of local
Laplace asymptotics from the real envelope and the Gamma modulus bound. -/

@[expose] public section
namespace ThisWork.LateralLocalData

open Set Filter Metric MeasureTheory
open scoped Topology

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

noncomputable def bankHeight (n : ℕ) : ℝ := mesoscopicHeight r (D.localData.index n)

theorem bankHeight_nonneg (n : ℕ) : 0 ≤ D.bankHeight n :=
  Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _

noncomputable def bankCost (n : ℕ) : ℝ :=
  (2 * (r : ℝ) - 1) * (|D.bankHeight n| ^ 2 + 2 * |D.bankHeight n|)

noncomputable def bankIntegrand (b k n : ℕ) (v u : ℝ) : ℂ :=
  (((u : ℂ) + (v : ℂ) * Complex.I) / (largeScale r (D.localData.index n) : ℂ)) ^ k *
    signedKernel (-1) r b A z 0 (D.localData.index n) ((u : ℂ) + (v : ℂ) * Complex.I)

noncomputable def bankMoment (b k n : ℕ) (v : ℝ) : ℂ :=
  ∫ u in Iic (1 / 2 : ℝ), D.bankIntegrand b k n v u

noncomputable def bankMass (b k n : ℕ) (v : ℝ) : ℝ :=
  ∫ u in Iic (1 / 2 : ℝ), ‖D.bankIntegrand b k n v u‖

theorem bankCost_scaled_tendsto (hr : 1 < r) :
    Tendsto (fun n => D.bankCost n / largeScale r (D.localData.index n)) atTop (𝓝 0) := by
  have ht := ((mesoscopicHeight_vertical_cost hr).comp D.localData.index_tendsto).const_mul (2 * (r : ℝ) - 1)
  simp only [mul_zero] at ht
  convert ht using 1
  ext n
  dsimp only [bankCost, bankHeight, Function.comp_def]
  ring

theorem bankIntegrand_continuous (hA : ∀ i, 0 < A i) (b k n : ℕ) (v : ℝ) :
    ContinuousOn (D.bankIntegrand b k n v) (Iic (1 / 2 : ℝ)) := by
  intro u hu
  have hx : ((u : ℂ) + (v : ℂ) * Complex.I).re < 1 := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
    have hu' : u ≤ 1 / 2 := hu
    linarith
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.mul (by fun_prop)
  exact ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + (v : ℂ) * Complex.I)
    (differentiableAt_lateralKernel hA b z (D.localData.index n) hx).continuousAt (by fun_prop)

private theorem integrable_exp_neg_abs {g : ℝ} (hg : 0 < g) :
    Integrable (fun t : ℝ => Real.exp (-g * |t|)) := by
  have hp : IntegrableOn (fun t : ℝ => Real.exp (-g * |t|)) (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hg) 0).congr_fun _ measurableSet_Ioi
    intro t ht
    simp only [abs_of_pos ht]
  have hm : IntegrableOn (fun t : ℝ => Real.exp (-g * |t|)) (Iic 0) := by
    apply (integrableOn_exp_mul_Iic hg 0).congr_fun _ measurableSet_Iic
    intro t ht
    dsimp only
    rw [abs_of_nonpos ht]
    congr 1
    ring
  simpa only [Iic_union_Ioi, integrableOn_univ] using hm.union hp

private theorem pow_mul_exp_neg_le {L g t : ℝ} (hL : 0 ≤ L) (hg : 0 < g) (ht : 0 ≤ t) (k : ℕ) :
    (L+t)^k * Real.exp (-g*t) ≤
      ((k.factorial : ℝ) / (g/2)^k * Real.exp (g/2*L)) * Real.exp (-(g/2)*t) := by
  have hg' : 0 < g/2 := half_pos hg
  have hf : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hb := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (g/2*(L+t))
    (mul_nonneg hg'.le (add_nonneg hL ht)) k)
  rw [mul_pow] at hb
  have hpow : (L+t)^k ≤ (k.factorial : ℝ) / (g/2)^k * Real.exp (g/2*(L+t)) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hg' k)).mpr
    simpa only [mul_comm] using hb
  refine (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem eventually_fullBank_absMass_bound (hr : 1 < r) (hA : ∀ i, 0 < A i)
    (hz : 0 < z) (b k : ℕ) :
    ∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ v : ℝ, |v| ≤ D.bankHeight n →
      IntegrableOn (D.bankIntegrand b k n v) (Iic (1 / 2 : ℝ)) ∧
      (∫ u in Iic (1 / 2 : ℝ), ‖D.bankIntegrand b k n v u‖) ≤
        B * (Real.sqrt (largeScale r (D.localData.index n)) * ‖D.saddleKernel b n‖) := by
  obtain ⟨C, _, g, hg, henv⟩ := D.eventually_fullBank_envelope hr hA hz b
  let L := saddleScale r A z + 2
  have hL : 0 ≤ L := by dsimp [L]; positivity [saddleScale_pos hA hz]
  let M := ((k.factorial : ℝ) / (g/2)^k * Real.exp (g/2*L)) * Real.exp (C+g)
  have hM : 0 ≤ M := by positivity
  let p (t : ℝ) := Real.exp (-(g/2) * |t|)
  have hp : Integrable p := integrable_exp_neg_abs (half_pos hg)
  have hp0 (t : ℝ) : 0 ≤ p t := Real.exp_nonneg _
  have hc : Tendsto (fun n => |(D.localData.center n).re|) atTop
      (𝓝 (saddleScale r A z)) := by
    simpa [Function.comp_def, abs_of_nonneg (saddleScale_pos hA hz).le] using
      (((Complex.continuous_re.tendsto _).comp D.localData.center_tendsto).abs)
  refine ⟨M * ∫ t, p t, mul_nonneg hM (integral_nonneg hp0), ?_⟩
  filter_upwards [henv, hc.eventually_lt_const (lt_add_one _),
    ((largeScale_tendsto hr).comp D.localData.index_tendsto).eventually_ge_atTop (1 : ℝ),
    ((mesoscopicHeight_scaled_ratio hr).comp D.localData.index_tendsto).eventually_lt_const one_pos]
    with n henv hcenter hR hheight v hv
  let R := largeScale r (D.localData.index n)
  let S := Real.sqrt R
  let a := D.realSaddlePoint n
  let K := ‖D.saddleKernel b n‖
  change 1 ≤ R at hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hS : 0 < S := Real.sqrt_pos.2 hR0
  have hS1 : 1 ≤ S := by simpa [S] using Real.sqrt_le_sqrt hR
  have hsqr : S^2 = R := Real.sq_sqrt hR0.le
  have hSR : S ≤ R := by nlinarith only [hS1, hsqr]
  have hvR : |v| ≤ R := hv.trans (by
    change mesoscopicHeight r (D.localData.index n) / R < 1 at hheight
    exact ((div_lt_one hR0).mp hheight).le)
  let P (u : ℝ) := (M*K) * p (S⁻¹*(u-a))
  have hP0 (u : ℝ) : 0 ≤ P u := mul_nonneg (mul_nonneg hM (norm_nonneg _)) (hp0 _)
  have hP : Integrable P :=
    ((hp.comp_mul_left' (inv_ne_zero hS.ne')).comp_sub_right a).const_mul (M*K)
  have hpt (u : ℝ) (hu : u ∈ Iic (1 / 2 : ℝ)) : ‖D.bankIntegrand b k n v u‖ ≤ P u := by
    let t := |u-a| / S
    have ht : 0 ≤ t := by positivity
    have hdist : t - 1 ≤ min ((u-a)^2/R) |u-a| := by
      apply le_min
      · have he : t^2 = (u-a)^2/R := by dsimp [t]; rw [div_pow, sq_abs, hsqr]
        rw [← he]
        nlinarith only [sq_nonneg (t - 1 / 2)]
      · have hh : t ≤ |u-a| := div_le_self (abs_nonneg _) hS1
        linarith
    have hK := henv u v hu hv
    have hweight : ‖((u : ℂ) + (v : ℂ)*Complex.I) / (R : ℂ)‖ ≤ L+t := by
      have ha : |a| = R * |(D.localData.center n).re| := by
        dsimp [a, realSaddlePoint]; rw [abs_mul, abs_of_pos hR0]
      have habs : |u| ≤ |u-a| + |a| := by simpa using abs_add_le (u-a) a
      rw [norm_div, Complex.norm_of_nonneg hR0.le]
      apply (div_le_iff₀ hR0).mpr
      have htri := norm_add_le (u : ℂ) ((v : ℂ)*Complex.I)
      simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs] at htri
      have htR := (div_le_div_of_nonneg_left (abs_nonneg (u-a)) hS hSR)
      change |u-a| / R ≤ t at htR
      have hdistR := (div_le_iff₀ hR0).mp htR
      dsimp only [L]
      rw [ha] at habs
      nlinarith only [htri, habs, hvR, hdistR, mul_le_mul_of_nonneg_right hcenter.le hR0.le, hR]
    have hdecay : Real.exp (C - g * min ((u-a)^2/R) |u-a|) ≤
        Real.exp (C+g) * Real.exp (-g*t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hdist hg.le]
    change ‖_ ^ k * _‖ ≤ P u
    rw [norm_mul, norm_pow]
    calc
      _ ≤ (L+t)^k * (K * (Real.exp (C+g) * Real.exp (-g*t))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hweight _) (hK.trans
          (mul_le_mul_of_nonneg_left hdecay (norm_nonneg _))) (norm_nonneg _) (by positivity)
      _ = ((L+t)^k * Real.exp (-g*t)) * (K * Real.exp (C+g)) := by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (pow_mul_exp_neg_le hL hg ht k)
          (show 0 ≤ K * Real.exp (C+g) by positivity)
        have he : |S⁻¹*(u-a)| = t := by rw [abs_mul, abs_of_pos (inv_pos.mpr hS)]; exact (div_eq_inv_mul _ _).symm
        dsimp only [P,p]
        rw [he]
        exact h.trans_eq (by dsimp only [M]; ring)
  have hf : IntegrableOn (D.bankIntegrand b k n v) (Iic (1/2 : ℝ)) := by
    refine (hP.integrableOn).mono' ((D.bankIntegrand_continuous hA b k n v).aestronglyMeasurable measurableSet_Iic) ?_
    exact (ae_restrict_mem measurableSet_Iic).mono hpt
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ u in Iic (1/2 : ℝ), P u := setIntegral_mono_on hf.norm hP.integrableOn measurableSet_Iic hpt
    _ ≤ ∫ u, P u := setIntegral_le_integral hP (Eventually.of_forall hP0)
    _ = _ := by
      dsimp only [P]
      rw [integral_const_mul]
      simp_rw [sub_eq_add_neg]
      rw [integral_add_right_eq_self (fun u => p (S⁻¹*u)),
        Measure.integral_comp_inv_mul_left, abs_of_pos hS, smul_eq_mul]
      ring

theorem bankIntegrand_integrable (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ v : ℝ, |v| ≤ D.bankHeight n →
      IntegrableOn (D.bankIntegrand b k n v) (Iic (1 / 2 : ℝ)) := by
  obtain ⟨_, _, h⟩ := D.eventually_fullBank_absMass_bound (by omega) hA hz b k
  exact h.mono (fun n hn v hv => (hn v hv).1)

theorem uniform_normalized_fullBank_mass_bound (hr : 3 ≤ r)
    (hA : ∀ i, 0 < A i) (hz : 0 < z) (b k : ℕ) :
    ∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ v : ℝ, |v| ≤ D.bankHeight n →
      ‖D.realNormalizer b n‖ * (∫ u in Iic (1 / 2 : ℝ), ‖D.bankIntegrand b k n v u‖) ≤ B := by
  obtain ⟨B, hB, hmass⟩ := D.eventually_fullBank_absMass_bound (by omega) hA hz b k
  obtain ⟨U, hU, hroot⟩ := D.localData.uniform_quadraticRoot_bounds one_ne_zero
  have hG : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  refine ⟨B * U / Real.Gamma (1 / 2 : ℝ), by positivity, ?_⟩
  filter_upwards [hmass, ((largeScale_tendsto (by omega : 1 < r)).comp D.localData.index_tendsto).eventually
    (eventually_gt_atTop (0 : ℝ))] with n hmass hR v hv
  let R := largeScale r (D.localData.index n)
  let K := ‖D.saddleKernel b n‖
  have hR0 : 0 < R := hR
  have hK : 0 < K := norm_pos_iff.mpr (D.saddleKernel_ne_zero hA b n)
  have he : ‖D.realNormalizer b n‖ * (Real.sqrt R * K) =
      ‖D.localData.quadraticRoot n‖ / Real.Gamma (1 / 2 : ℝ) := by
    rw [realNormalizer, D.localData.normalizer_norm hR0, norm_one, mul_one,
      ← Real.sqrt_eq_rpow]
    change ‖D.localData.quadraticRoot n‖ * Real.sqrt R / (Real.Gamma (1 / 2 : ℝ) * R * K) *
      (Real.sqrt R * K) = _
    field_simp
    rw [Real.sq_sqrt hR0.le]
  calc
    _ ≤ ‖D.realNormalizer b n‖ * (B * (Real.sqrt R * K)) :=
      mul_le_mul_of_nonneg_left (hmass v hv).2 (norm_nonneg _)
    _ = B * (‖D.realNormalizer b n‖ * (Real.sqrt R * K)) := by ring
    _ ≤ _ := by
      rw [he, mul_div_assoc]
      gcongr
      exact (hroot n).1

theorem uniform_normalized_bank_mass_bound (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) :
    ∃ B ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ v : ℝ, |v| ≤ D.bankHeight n →
      ‖D.realNormalizer b n‖ * D.bankMass b k n v ≤ B := by
  exact D.uniform_normalized_fullBank_mass_bound hr hA hz b k

end ThisWork.LateralLocalData
