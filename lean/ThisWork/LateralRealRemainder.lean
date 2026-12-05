module

public import ThisWork.LateralWindowGeometry
public import ThisWork.LateralRealMajorant
public import ThisWork.WindowRemainder
public import ThisWork.PolynomialTailMajorant
public import ThisWork.RealMomentScaling

/-! The full regular real contour differs from its shared Neuschel window
by an exponentially smaller, integrable remainder, for every moment. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric MeasureTheory
open scoped Topology

noncomputable def lateralRealMoment (r b : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ) (n k : ℕ) : ℂ :=
  ∫ x in Iic (1 / 2 : ℝ), ((x : ℂ) / (largeScale r n : ℂ)) ^ k * signedKernel (-1) r b A z 0 n x

namespace LateralLocalData

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

noncomputable def outsideRealMomentNorm (b k n : ℕ) : ℝ :=
  ∫ x in Iic (1 / 2 : ℝ),
    (Ioc (largeScale r (D.localData.index n) * ((D.localData.center n).re - D.localData.realWindowLeft))
      (largeScale r (D.localData.index n) * ((D.localData.center n).re + D.localData.realWindowRight)))ᶜ.indicator
      (fun x : ℝ => ‖((x : ℂ) / (largeScale r (D.localData.index n) : ℂ)) ^ k *
        signedKernel (-1) r b A z 0 (D.localData.index n) x‖) x

theorem real_moment_remainder_with_abs (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z) (b k : ℕ) :
    ∃ g > 0, ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      IntegrableOn (fun x : ℝ => ((x : ℂ) / (largeScale r (D.localData.index n) : ℂ)) ^ k *
        signedKernel (-1) r b A z 0 (D.localData.index n) x) (Iic (1 / 2 : ℝ)) ∧
      ‖lateralRealMoment r b A z (D.localData.index n) k -
        (largeScale r (D.localData.index n) : ℂ) * D.realWindowMoment b k n‖ ≤
        C * (1 + largeScale r (D.localData.index n)) * commonScale r b A z (D.localData.index n) *
          Real.exp ((((r : ℝ) * saddleScale r A z) - g) * largeScale r (D.localData.index n)) ∧
      D.outsideRealMomentNorm b k n ≤
        C * (1 + largeScale r (D.localData.index n)) * commonScale r b A z (D.localData.index n) *
          Real.exp ((((r : ℝ) * saddleScale r A z) - g) * largeScale r (D.localData.index n)) := by
  obtain ⟨T, hT, hTc, g, hg, hb⟩ := lateral_real_remainder_majorant hr hA hz D.halfWidth_pos b k
  refine ⟨g, hg, T ^ k * (T + 2), by positivity, ?_⟩
  filter_upwards [D.localData.index_tendsto.eventually hb, D.realWindow_geometry (by omega : 1 < r),
    ((largeScale_tendsto (by omega : 1 < r)).comp D.localData.index_tendsto).eventually
      (eventually_ge_atTop (1 : ℝ))] with n hn hgeo hR1
  let R := largeScale r (D.localData.index n)
  let F : ℂ → ℂ := signedKernel (-1) r b A z 0 (D.localData.index n)
  let f : ℝ → ℂ := fun x => ((x : ℂ) / (R : ℂ)) ^ k * F x
  let B := commonScale r b A z (D.localData.index n) *
    Real.exp ((((r : ℝ) * saddleScale r A z) - g) * R)
  let M := T ^ k * B
  obtain ⟨hR, hlr, hrd, hlow, hout⟩ := hgeo
  change 1 ≤ R at hR1
  have hB : 0 < B := mul_pos (commonScale_pos hA hz b (D.localData.index n)) (Real.exp_pos _)
  have hM : 0 ≤ M := mul_nonneg (pow_nonneg (by linarith : 0 ≤ T) k) hB.le
  have hTl : saddleScale r A z + 1 ≤ T := by linarith [D.halfWidth_pos]
  have hal := hlow T hTl
  have hcont : ContinuousOn f (Iic (1 / 2 : ℝ)) := by
    intro x hx
    change x ≤ (1 / 2 : ℝ) at hx
    have hfx : ContinuousAt (fun x : ℝ => F x) x :=
      ContinuousAt.comp (f := fun x : ℝ => (x : ℂ))
        (differentiableAt_lateralKernel hA b z (D.localData.index n)
          (by change x < 1; linarith : (x : ℂ).re < 1)).continuousAt (by fun_prop)
    exact ((show ContinuousAt (fun x : ℝ => ((x : ℂ) / (R : ℂ)) ^ k) x by fun_prop).mul hfx).continuousWithinAt
  have hanchor : ‖F (-(R : ℂ) * (T : ℂ))‖ ≤ B := by
    have hdist := hout (-(R * T)) (fun hx => not_lt_of_ge hal hx.1)
    have hp := hn.1 (-(R * T)) le_rfl (by nlinarith : -(R * T) ≤ 1 / 2) hdist
    have he : -(R : ℂ) * (T : ℂ) = ((-(R * T) : ℝ) : ℂ) := by push_cast; ring
    rw [he]
    exact hp
  have htail : ∀ x : ℝ, x ≤ -(R * T) → ‖f x‖ ≤ M * Real.exp (x - -(R * T)) := by
    intro x hx
    have h := Analytic.scaled_polynomial_tail_bound F hR1 hT k hanchor hn.2 x hx
    simpa only [sub_neg_eq_add] using h
  have hwindow : ∀ x ∈ Icc (-(R * T)) (1 / 2 : ℝ),
      x ∉ Ioc (R * ((D.localData.center n).re - D.localData.realWindowLeft))
        (R * ((D.localData.center n).re + D.localData.realWindowRight)) → ‖f x‖ ≤ M := by
    intro x hx hnot
    have hp := hn.1 x hx.1 hx.2 (hout x hnot)
    have hw : ‖(x : ℂ) / (R : ℂ)‖ ≤ T := by
      rw [norm_div, Complex.norm_of_nonneg (by linarith : 0 ≤ R), Complex.norm_real, Real.norm_eq_abs]
      apply (div_le_iff₀ (show 0 < R from hR)).mpr
      apply abs_le.mpr
      constructor
      · nlinarith [hx.1]
      · nlinarith [hx.2, mul_le_mul_of_nonneg_left hT (show 0 ≤ R by linarith)]
    dsimp only [f, M]
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw k) hp (norm_nonneg _) (by positivity)
  obtain ⟨hfi, hbound, habs⟩ := Analytic.norm_integral_Iic_sub_window_le hal hlr hrd hM hcont hwindow htail
  refine ⟨hfi, ?_, ?_⟩
  · rw [Analytic.scaled_real_moment_window F hR k] at hbound
    change ‖lateralRealMoment r b A z (D.localData.index n) k - (R : ℂ) * D.realWindowMoment b k n‖ ≤
      M * (1 + 1 / 2 - -(R * T)) at hbound
    have hlen : 1 + 1 / 2 - -(R * T) ≤ (T + 2) * (1 + R) := by nlinarith
    exact hbound.trans ((mul_le_mul_of_nonneg_left hlen hM).trans_eq (by dsimp only [M, B]; ring))
  · change D.outsideRealMomentNorm b k n ≤ M * (1 + 1 / 2 - -(R * T)) at habs
    have hlen : 1 + 1 / 2 - -(R * T) ≤ (T + 2) * (1 + R) := by nlinarith
    exact habs.trans ((mul_le_mul_of_nonneg_left hlen hM).trans_eq (by dsimp only [M, B]; ring))

theorem real_moment_remainder (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z) (b k : ℕ) :
    ∃ g > 0, ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      IntegrableOn (fun x : ℝ => ((x : ℂ) / (largeScale r (D.localData.index n) : ℂ)) ^ k *
        signedKernel (-1) r b A z 0 (D.localData.index n) x) (Iic (1 / 2 : ℝ)) ∧
      ‖lateralRealMoment r b A z (D.localData.index n) k -
        (largeScale r (D.localData.index n) : ℂ) * D.realWindowMoment b k n‖ ≤
        C * (1 + largeScale r (D.localData.index n)) * commonScale r b A z (D.localData.index n) *
          Real.exp ((((r : ℝ) * saddleScale r A z) - g) * largeScale r (D.localData.index n)) := by
  obtain ⟨g, hg, C, hC, hb⟩ := D.real_moment_remainder_with_abs hr hA hz b k
  exact ⟨g, hg, C, hC, hb.mono (fun _ hn => ⟨hn.1, hn.2.1⟩)⟩

end LateralLocalData
end ThisWork
