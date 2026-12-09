module

public import ThisWork.LateralConcavity
public import ThisWork.LateralVerticalBounds
public import ThisWork.MesoscopicScale

/-! Pointwise control on the whole displaced bank from the real envelope. -/

@[expose] public section
namespace ThisWork.LateralLocalData

open Filter
open scoped Topology

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

set_option maxHeartbeats 500000 in
theorem eventually_fullBank_envelope (hr : 1 < r) (hA : ∀ i, 0 < A i) (hz : 0 < z) (b : ℕ) :
    ∃ C > 0, ∃ g > 0, ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, u ≤ 1 / 2 →
      |v| ≤ mesoscopicHeight r (D.localData.index n) →
      ‖signedKernel (-1) r b A z 0 (D.localData.index n)
        ((u : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      ‖D.saddleKernel b n‖ * Real.exp
        (C - g * min ((u - D.realSaddlePoint n) ^ 2 / largeScale r (D.localData.index n))
          |u - D.realSaddlePoint n|) := by
  let c := saddleScale r A z
  have hc : 0 < c := saddleScale_pos hA hz
  let κ := c / 4
  have hκ : 0 < κ := by positivity
  let q := 1 / (2 * (2 * c + 2))
  have hq : 0 < q := by positivity
  let g := q / 2
  have hg : 0 < g := by positivity
  let η := min (κ ^ 2) κ
  have hη : 0 < η := lt_min (by positivity) hκ
  have hcenter := Complex.continuous_re.tendsto _ |>.comp D.localData.center_tendsto
  have hcenter' : Tendsto (fun n => (D.localData.center n).re) atTop (𝓝 (-c)) := by
    simpa [Function.comp_def, c] using hcenter
  have hnear := hcenter'.eventually (Ioo_mem_nhds (show -2 * c < -c by linarith)
    (show -c < -2 * κ by dsimp [κ]; linarith))
  have hsmall := ((mesoscopicHeight_quadratic_cost hr).comp D.localData.index_tendsto)
  have hcost := (hsmall.const_mul (3 * (r : ℝ))).eventually_lt_const
    (by simpa only [mul_zero] using (mul_pos hg hη))
  refine ⟨(r : ℝ) / κ + 1, by positivity, g, hg, ?_⟩
  filter_upwards [D.eventually_realSaddlePoint_envelope (by omega) hA b, hnear, hcost,
    hsmall.eventually_lt_const one_pos,
    ((largeScale_tendsto hr).comp D.localData.index_tendsto).eventually_ge_atTop (1 : ℝ)]
    with n henv hcenter hfar hsmall hR u v hu hv
  let R := largeScale r (D.localData.index n)
  let a := D.realSaddlePoint n
  let d := |u - a|
  let m := min ((u-a)^2 / R) d
  change 1 ≤ R at hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hd : 0 ≤ d := abs_nonneg _
  have hm : 0 ≤ m := le_min (by positivity) hd
  have ha₁ : 1 - a ≤ (2*c+1)*R := by
    dsimp only [a, realSaddlePoint]
    change -2*c < (D.localData.center n).re ∧ _ at hcenter
    nlinarith only [hR, mul_le_mul_of_nonneg_right hcenter.1.le hR0.le]
  have ha₂ : a ≤ -2*κ*R := by
    change _ ∧ (D.localData.center n).re < -2*κ at hcenter
    dsimp only [a, realSaddlePoint]
    nlinarith [mul_le_mul_of_nonneg_right hcenter.2.le hR0.le]
  have hden : 0 < 2 * (1 - a + d) := by nlinarith
  have hdecay : q * m ≤ (u-a)^2 / (2 * (1-a+d)) := by
    apply (le_div_iff₀ hden).mpr
    have hmR := min_le_left ((u-a)^2 / R) d
    have hmd := min_le_right ((u-a)^2 / R) d
    have hd2 : d ^ 2 = (u-a)^2 := sq_abs _
    by_cases h : d ≤ R
    · have hh : 2 * (1 - a + d) ≤ 2 * (2*c+2)*R := by linarith
      have he : q * (2 * (2*c+2)*R) = R := by
        dsimp only [q]
        field_simp
      calc
        _ ≤ q * m * (2 * (2*c+2)*R) :=
          mul_le_mul_of_nonneg_left hh (mul_nonneg hq.le hm)
        _ = m * R := by linear_combination m * he
        _ ≤ _ := (le_div_iff₀ hR0).mp hmR
    · have hh : 2 * (1 - a + d) ≤ 2 * (2*c+2)*d := by nlinarith
      have he : q * (2 * (2*c+2)*d) = d := by
        dsimp only [q]
        field_simp
      calc
        _ ≤ q * m * (2 * (2*c+2)*d) :=
          mul_le_mul_of_nonneg_left hh (mul_nonneg hq.le hm)
        _ = m * d := by linear_combination m * he
        _ ≤ d*d := mul_le_mul_of_nonneg_right hmd hd
        _ = _ := (pow_two d).symm.trans hd2
  let V := (r : ℝ) * (v^2/2 * (1/(1-u)^2 + 1/(1-u)))
  have hu1 : u < 1 := by linarith
  have hv2 : v^2 ≤ mesoscopicHeight r (D.localData.index n)^2 := by
    rw [← sq_abs v]
    exact pow_le_pow_left₀ (abs_nonneg _) hv _
  have hV : V ≤ (r : ℝ) / κ + 1 + g*m := by
    by_cases h : d ≤ κ*R
    · have hdu : u - a ≤ d := le_abs_self _
      have huκ : κ*R ≤ 1-u := by linarith
      have hu' : 1 ≤ 1-u := by nlinarith
      have hdinv := one_div_le_one_div_of_le (mul_pos hκ hR0) huκ
      have hdsq := one_div_le_one_div_of_le (show 0 < 1-u by linarith) (show 1-u ≤ (1-u)^2 by nlinarith)
      have hh : V ≤ (r : ℝ) * (v^2 / (κ*R)) := by
        dsimp only [V]
        gcongr
        rw [div_eq_mul_one_div (v^2) (κ*R)]
        nlinarith [mul_le_mul_of_nonneg_left hdinv (sq_nonneg v),
          mul_le_mul_of_nonneg_left hdsq (sq_nonneg v)]
      have hvR : v^2 ≤ R := hv2.trans (by simpa only [one_mul] using ((div_lt_iff₀ hR0).mp hsmall).le)
      have hh' : (r : ℝ) * (v^2 / (κ*R)) ≤ (r : ℝ) / κ := by
        rw [show (r : ℝ) / κ = r * (R / (κ*R)) by field_simp]
        gcongr
      linarith [hh.trans hh', mul_nonneg hg.le hm]
    · have hu' : (1:ℝ)/2 ≤ 1-u := by linarith
      have hdinv : 1 / (1-u) ≤ 2 := by
        apply (div_le_iff₀ (by linarith : 0 < 1-u)).mpr
        linarith
      have hdsq : 1 / (1-u)^2 ≤ 4 := by
        apply (div_le_iff₀ (by positivity : 0 < (1-u)^2)).mpr
        nlinarith
      have hh : V ≤ 3*(r : ℝ)*mesoscopicHeight r (D.localData.index n)^2 := by
        dsimp only [V]
        calc
          _ ≤ (r : ℝ) * (v^2/2 * (4+2)) := by gcongr
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hv2 (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
      have hηm : η*R ≤ m := by
        apply le_min
        · apply (le_div_iff₀ hR0).mpr
          rw [← sq_abs (u-a)]
          have hh := mul_le_mul_of_nonneg_right (min_le_left (κ^2) κ) (sq_nonneg R)
          have hh' := pow_le_pow_left₀ (by positivity : 0 ≤ κ*R) (le_of_not_ge h) 2
          change η * R ^ 2 ≤ (κ ^ 2) * R ^ 2 at hh
          exact (by nlinarith only [hh, hh'] : (η * R) * R ≤ |u-a| ^ 2)
        · exact (mul_le_mul_of_nonneg_right (min_le_right (κ^2) κ) hR0.le).trans (le_of_not_ge h)
      have hh' : 3*(r : ℝ)*mesoscopicHeight r (D.localData.index n)^2 ≤ g*m := by
        calc
          _ ≤ g*(η*R) := by
            change 3*(r : ℝ) * (mesoscopicHeight r (D.localData.index n)^2 / R) < g*η at hfar
            have hh := mul_le_mul_of_nonneg_right hfar.le hR0.le
            simpa only [mul_assoc (3*(r : ℝ)), div_mul_cancel₀ _ hR0.ne', mul_assoc g] using hh
          _ ≤ _ := mul_le_mul_of_nonneg_left hηm hg.le
      linarith [hh.trans hh', show 0 ≤ (r : ℝ) / κ by positivity]
  calc
    _ ≤ ‖signedKernel (-1) r b A z 0 (D.localData.index n) u‖ * Real.exp V :=
      norm_lateralKernel_vertical_product hA b _ z hu1
    _ ≤ (‖D.saddleKernel b n‖ * Real.exp (-(u-a)^2 / (2*(1-a+d)))) * Real.exp V :=
      mul_le_mul_of_nonneg_right (henv u hu1) (Real.exp_nonneg _)
    _ = ‖D.saddleKernel b n‖ * Real.exp (-(u-a)^2 / (2*(1-a+d)) + V) := by
      rw [Real.exp_add, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (norm_nonneg _)
      change -(u-a)^2 / (2*(1-a+d)) + V ≤ (r : ℝ)/κ + 1 - g*m
      rw [neg_div]
      dsimp only [g] at hV ⊢
      nlinarith only [hV, hdecay]

end ThisWork.LateralLocalData
