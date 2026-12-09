module

public import ThisWork.LateralFullBankBounds
public import ThisWork.LateralSaddleGrowth
public import ThisWork.LateralTailBounds

/-! A fixed scaled distance from the real saddle gives an exponential gap,
including the bounded end of the unscaled contour. -/

@[expose] public section
namespace ThisWork.LateralLocalData

open Set Filter Metric
open scoped Topology

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

theorem lateral_real_remainder_majorant (hr : 3 ≤ r)
    (hA : ∀ i, 0 < A i) (hz : 0 < z) {h : ℝ} (hh : 0 < h) (b k : ℕ) :
    ∃ T ≥ 1, saddleScale r A z + h + 1 ≤ T ∧ ∃ g > 0, ∀ᶠ n : ℕ in atTop,
      (∀ x : ℝ, -(largeScale r (D.localData.index n) * T) ≤ x → x ≤ 1 / 2 →
        h ≤ |x / largeScale r (D.localData.index n) + saddleScale r A z| →
        ‖signedKernel (-1) r b A z 0 (D.localData.index n) x‖ ≤ commonScale r b A z (D.localData.index n) *
          Real.exp ((((r : ℝ) * saddleScale r A z) - g) * largeScale r (D.localData.index n))) ∧
      (∀ t : ℝ, T ≤ t → ‖signedKernel (-1) r b A z 0 (D.localData.index n)
        (-(largeScale r (D.localData.index n) : ℂ) * (t : ℂ))‖ ≤
        ‖signedKernel (-1) r b A z 0 (D.localData.index n)
          (-(largeScale r (D.localData.index n) : ℂ) * (T : ℂ))‖ *
          Real.exp (-((k : ℝ) + 1) * largeScale r (D.localData.index n) * (t - T))) := by
  obtain ⟨T₀, hT₀, htail⟩ := uniform_lateral_real_tail_decay hr hA b z ((k : ℝ) + 1)
  let T := max T₀ (saddleScale r A z + h + 1)
  obtain ⟨C, hC, p, hp, hdecay⟩ := D.eventually_fullBank_envelope (by omega) hA hz b
  obtain ⟨B, hB, hgrowth⟩ := D.saddleKernel_growth hr hA hz b
  let d := min ((h/2)^2) (h/2)
  have hd : 0 < d := lt_min (by positivity) (half_pos hh)
  let g := p*d/2
  have hg : 0 < g := by positivity
  have hctr : Tendsto (fun n => |(D.localData.center n).re + saddleScale r A z|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (((Complex.continuous_re.tendsto _).comp D.localData.center_tendsto).add_const (saddleScale r A z)).abs
  have hRlim := (largeScale_tendsto (show 1 < r by omega)).comp D.localData.index_tendsto
  have hsmall := ((smallParameter_tendsto (show 0 < r by omega)).comp D.localData.index_tendsto).const_mul B
  refine ⟨T, hT₀.trans (le_max_left _ _), le_max_right _ _, g, hg, ?_⟩
  filter_upwards [D.localData.index_tendsto.eventually htail, hdecay, hgrowth,
    hctr.eventually_lt_const (half_pos hh), hRlim.eventually_ge_atTop (4*C/(p*d)),
    hRlim.eventually_gt_atTop (0 : ℝ),
    hsmall.eventually_lt_const (by simpa only [mul_zero] using (show 0 < p*d/4 by positivity))]
    with n htail hdecay hK hctr hlarge hR hsmall
  let R := largeScale r (D.localData.index n)
  have hR0 : 0 < R := hR
  change 4 * C / (p*d) ≤ R at hlarge
  change B * smallParameter r (D.localData.index n) < p*d/4 at hsmall
  refine ⟨fun x _ hx hdist => ?_, fun t ht => htail T (le_max_left _ _) t ht⟩
  let a := D.realSaddlePoint n
  have ha : a / R = (D.localData.center n).re := by
    change R * (D.localData.center n).re / R = _
    exact mul_div_cancel_left₀ _ hR0.ne'
  have htri := abs_add_le (x/R - a/R) (a/R + saddleScale r A z)
  rw [show x / R - a / R + (a / R + saddleScale r A z) =
    x / R + saddleScale r A z by ring, ← sub_div, abs_div, abs_of_pos hR0, ha] at htri
  have hhx : h/2 * R ≤ |x-a| := (le_div_iff₀ hR0).mp (by linarith)
  have hdx : d*R ≤ min ((x-a)^2/R) |x-a| := by
    apply le_min
    · apply (le_div_iff₀ hR0).mpr
      rw [← sq_abs (x-a)]
      have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ h/2*R) hhx 2
      have h₂ := mul_le_mul_of_nonneg_right (min_le_left ((h/2)^2) (h/2)) (sq_nonneg R)
      change d * R^2 ≤ (h/2)^2 * R^2 at h₂
      nlinarith only [h₁, h₂]
    · exact (mul_le_mul_of_nonneg_right (min_le_right ((h/2)^2) (h/2)) hR0.le).trans hhx
  have hscale := commonScale_pos hA hz b (D.localData.index n)
  have hKpos := norm_pos_iff.mpr (D.saddleKernel_ne_zero hA b n)
  have hconst : C ≤ (p*d/4)*R := by
    have hh := (div_le_iff₀ (mul_pos hp hd)).mp hlarge
    linarith
  have herr := mul_le_mul_of_nonneg_right hsmall.le hR0.le
  have hloss := mul_le_mul_of_nonneg_left hdx hp.le
  have hb := hdecay x 0 hx (by simp [mesoscopicHeight]; positivity)
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hb
  refine hb.trans ?_
  rw [← Real.exp_log hKpos, ← Real.exp_add, ← Real.exp_log hscale, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp only [g]
  have hKupper := (abs_le.mp hK).2
  change Real.log ‖D.saddleKernel b n‖ -
    Real.log (commonScale r b A z (D.localData.index n)) -
      R*((r : ℝ)*saddleScale r A z) ≤ B*(R*smallParameter r (D.localData.index n)) at hKupper
  change Real.log ‖D.saddleKernel b n‖ + (C - p * min ((x-a)^2/R) |x-a|) ≤
    Real.log (commonScale r b A z (D.localData.index n)) +
      ((r : ℝ)*saddleScale r A z - p*d/2)*R
  nlinarith only [hKupper, hconst, herr, hloss]

end ThisWork.LateralLocalData
