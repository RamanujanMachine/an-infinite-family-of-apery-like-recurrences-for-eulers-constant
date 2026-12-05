module

public import ThisWork.LateralWindowGeometry

/-! The real saddle window stays a fixed scaled distance from the origin,
so its mesoscopic vertical displacement has uniformly negligible cost. -/

@[expose] public section
namespace ThisWork.LateralLocalData

open Set Filter Metric
open scoped Topology OnePoint

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

theorem realWindowRight_lt_saddleScale : D.localData.realWindowRight < saddleScale r A z := by
  have h := D.disk_left (D.localData.realWindowRight_mem ∞)
  change ((D.localData.realWindowRight : ℂ) + D.family.saddle (Analytic.parameterShift D.localData.shift ∞)).re < 0 at h
  rw [show Analytic.parameterShift D.localData.shift ∞ = ∞ from rfl, D.family.saddle_limit] at h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re] at h
  linarith

theorem realWindow_bank_geometry (hr : 1 < r) (hA : ∀ i, 0 < A i) (hz : 0 < z) :
    ∃ κ > 0, ∀ᶠ n : ℕ in atTop,
      largeScale r (D.localData.index n) * ((D.localData.center n).re + D.localData.realWindowRight) ≤ -κ * largeScale r (D.localData.index n) ∧
      largeScale r (D.localData.index n) * ((D.localData.center n).re + D.localData.realWindowRight) ≤ -1 ∧
      ∀ x ∈ Ioc (largeScale r (D.localData.index n) * ((D.localData.center n).re - D.localData.realWindowLeft))
        (largeScale r (D.localData.index n) * ((D.localData.center n).re + D.localData.realWindowRight)),
        ‖(x : ℂ) / (largeScale r (D.localData.index n) : ℂ)‖ ≤ saddleScale r A z + 1 := by
  let κ := (saddleScale r A z - D.localData.realWindowRight) / 2
  have hκ : 0 < κ := half_pos (sub_pos.mpr D.realWindowRight_lt_saddleScale)
  have ht : Tendsto (fun n => (D.localData.center n).re + D.localData.realWindowRight) atTop
      (𝓝 (-saddleScale r A z + D.localData.realWindowRight)) := by
    simpa only [Complex.neg_re, Complex.ofReal_re, Function.comp_def] using
      ((Complex.continuous_re.tendsto _).comp D.localData.center_tendsto).add_const D.localData.realWindowRight
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [D.realWindow_geometry hr, ht.eventually_lt_const (show -saddleScale r A z + D.localData.realWindowRight < -κ by dsimp only [κ]; linarith [D.realWindowRight_lt_saddleScale]),
    ((largeScale_tendsto hr).comp D.localData.index_tendsto).eventually (eventually_ge_atTop (1 / κ))]
    with n hgeo hn hRn
  obtain ⟨hR, _, _, hlow, _⟩ := hgeo
  change 1 / κ ≤ largeScale r (D.localData.index n) at hRn
  have hκR : 1 ≤ κ * largeScale r (D.localData.index n) := by nlinarith [(div_le_iff₀ hκ).mp hRn]
  have htop : largeScale r (D.localData.index n) * ((D.localData.center n).re + D.localData.realWindowRight) ≤
      -κ * largeScale r (D.localData.index n) := by nlinarith [mul_le_mul_of_nonneg_left hn.le hR.le]
  have htop1 : largeScale r (D.localData.index n) * ((D.localData.center n).re + D.localData.realWindowRight) ≤ -1 := by linarith
  refine ⟨htop, htop1, fun x hx => ?_⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_of_nonneg hR.le]
  apply (div_le_iff₀ hR).mpr
  apply abs_le.mpr
  have hc := saddleScale_pos hA hz
  constructor
  · nlinarith [hx.1, hlow (saddleScale r A z + 1) le_rfl]
  · nlinarith [hx.2, mul_pos hR (by linarith : 0 < saddleScale r A z + 1)]

end ThisWork.LateralLocalData
