module

public import ThisWork.LateralLocalData

/-! The moving real saddle window contains a fixed neighborhood of its
limiting saddle and stays inside the admissible left half-plane. -/

@[expose] public section
namespace ThisWork.LateralLocalData

open Set Filter Metric
open scoped Topology OnePoint

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

noncomputable def halfWidth : ℝ := min D.localData.realWindowLeft D.localData.realWindowRight / 2

theorem halfWidth_pos : 0 < D.halfWidth :=
  half_pos (lt_min D.localData.realWindowLeft_pos D.localData.realWindowRight_pos)

theorem realWindow_geometry (hr : 1 < r) :
    ∀ᶠ n : ℕ in atTop,
      0 < largeScale r (D.localData.index n) ∧
      largeScale r (D.localData.index n) * ((D.localData.center n).re - D.localData.realWindowLeft) ≤
        largeScale r (D.localData.index n) * ((D.localData.center n).re + D.localData.realWindowRight) ∧
      largeScale r (D.localData.index n) * ((D.localData.center n).re + D.localData.realWindowRight) ≤ 1 / 2 ∧
      (∀ T : ℝ, saddleScale r A z + 1 ≤ T → -(largeScale r (D.localData.index n) * T) ≤
        largeScale r (D.localData.index n) * ((D.localData.center n).re - D.localData.realWindowLeft)) ∧
      (∀ x : ℝ, x ∉ Ioc
        (largeScale r (D.localData.index n) * ((D.localData.center n).re - D.localData.realWindowLeft))
        (largeScale r (D.localData.index n) * ((D.localData.center n).re + D.localData.realWindowRight)) →
        D.halfWidth ≤ |x / largeScale r (D.localData.index n) + saddleScale r A z|) := by
  have ht : Tendsto (fun n => |(D.localData.center n).re + saddleScale r A z|) atTop (𝓝 0) := by
    simpa only [Complex.neg_re, Complex.ofReal_re, neg_add_cancel, abs_zero, Function.comp_def] using
      (((Complex.continuous_re.tendsto _).comp D.localData.center_tendsto).add_const (saddleScale r A z)).abs
  have hsmall := ht.eventually_lt_const (lt_min D.halfWidth_pos (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hsmall, ((largeScale_tendsto hr).comp D.localData.index_tendsto).eventually
    (eventually_gt_atTop (0 : ℝ))] with n hn hR
  change 0 < largeScale r (D.localData.index n) at hR
  have hσh := abs_lt.mp (hn.trans_le (min_le_left _ _))
  have hσq := abs_lt.mp (hn.trans_le (min_le_right _ _))
  have hwm : 2 * D.halfWidth ≤ D.localData.realWindowLeft := by
    dsimp only [halfWidth]
    linarith [min_le_left D.localData.realWindowLeft D.localData.realWindowRight]
  have hwp : 2 * D.halfWidth ≤ D.localData.realWindowRight := by
    dsimp only [halfWidth]
    linarith [min_le_right D.localData.realWindowLeft D.localData.realWindowRight]
  have hright : (D.localData.center n).re + D.localData.realWindowRight < 0 := by
    have h := D.disk_left (D.localData.realWindowRight_mem (n : OnePoint ℕ))
    change D.localData.realWindowRight + (D.localData.center n).re < 0 at h
    linarith
  refine ⟨hR, mul_le_mul_of_nonneg_left (by linarith [D.localData.realWindowLeft_pos,
    D.localData.realWindowRight_pos]) hR.le, by nlinarith, ?_, ?_⟩
  · intro T hT
    have h := D.localData.realWindowLeft_lt_quarter
    nlinarith [mul_le_mul_of_nonneg_left
      (show -T ≤ (D.localData.center n).re - D.localData.realWindowLeft by linarith) hR.le]
  · intro x hx
    by_cases hxl : x ≤ largeScale r (D.localData.index n) * ((D.localData.center n).re - D.localData.realWindowLeft)
    · have hs : x / largeScale r (D.localData.index n) ≤ (D.localData.center n).re - D.localData.realWindowLeft :=
        (div_le_iff₀ hR).mpr (by nlinarith)
      nlinarith [neg_le_abs (x / largeScale r (D.localData.index n) + saddleScale r A z)]
    · have hxu : largeScale r (D.localData.index n) * ((D.localData.center n).re + D.localData.realWindowRight) < x := by
        by_contra! hu
        exact hx ⟨lt_of_not_ge hxl, hu⟩
      have hs : (D.localData.center n).re + D.localData.realWindowRight < x / largeScale r (D.localData.index n) :=
        (lt_div_iff₀ hR).mpr (by nlinarith)
      nlinarith [le_abs_self (x / largeScale r (D.localData.index n) + saddleScale r A z)]

end ThisWork.LateralLocalData
