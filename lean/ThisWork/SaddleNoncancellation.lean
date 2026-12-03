module

public import ThisWork.SaddleAsymptotics
public import ThisWork.CanonicalSaddles
public import ThisWork.CenterNoncancellation

/-! One Vandermonde noncancellation bound for all original saddle branches. -/

@[expose] public section
namespace ThisWork

open Set Filter
open scoped Topology

theorem canonical_zeroCenter_noncancellation {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z) :
    ∃ K > 0, ∀ᶠ n : ℕ in atTop, ∀ a : Fin r → ℂ, ∀ j : Fin r,
      ‖a j‖ * ‖branchIntegral r 0 A z (branchLabel r j) n‖ ≤
        K * (n : ℝ) ^ (r - 1) * ‖∑ i, a i • branchIntegral r 0 A z (branchLabel r i) n‖ := by
  classical
  let D (i : Fin r) := Classical.choice (branch_saddle_asymptotics hr hA hz i)
  let b : ℕ → Fin r → ℂ := fun n i => (D i).normalizer n
  let T (n : ℕ) := (powerMomentTransform r n).toContinuousLinearMap
  have hζ : Function.Injective (fun i : Fin r => (saddleScale r A z : ℂ) * Phase.rho (branchAngle r i)) := by
    intro i k hik
    apply branchRho_injective (by omega : 0 < r)
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (saddleScale_pos hA hz).ne') hik
  have hb : ∀ᶠ n : ℕ in atTop, ∀ i, b n i ≠ 0 :=
    Filter.eventually_all.mpr (fun i => (D i).eventually_normalizer_ne_zero)
  obtain ⟨C, hC, hnc⟩ := Analytic.eventually_noncancellation_of_normalized_moments hζ T b hb
    (fun i k => (D i).moments k)
  let L : Fin r → Fin r → ℂ := fun i k => ((saddleScale r A z : ℂ) * Phase.rho (branchAngle r i)) ^ k.val
  have hconv : Tendsto (fun n => fun i k => b n i * powerMomentTransform r n
      (branchIntegral r 0 A z (branchLabel r i) n) k) atTop (𝓝 L) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr
      ((D i).moments))
  let M := ‖L‖ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨M * C, by positivity, ?_⟩
  filter_upwards [hnc, hb, hconv.norm.eventually_lt_const (lt_add_one ‖L‖),
    (largeScale_tendsto (show 1 < r by omega)).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with n hn hbn hnm hR hn1 a j
  have hcomponents (k : Fin r) :
      ‖b n j * powerMomentTransform r n (branchIntegral r 0 A z (branchLabel r j) n) k‖ ≤ M :=
    (norm_le_pi_norm _ k).trans ((norm_le_pi_norm _ j).trans hnm.le)
  have hV := norm_vector_le_of_normalized_power_moments (by omega : 0 < r) hn1 hR
    hM.le (hbn j) (branchIntegral r 0 A z (branchLabel r j) n) hcomponents
  have hT : ‖T n‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa only [T, LinearMap.coe_toContinuousLinearMap', one_mul] using
      norm_powerMomentTransform_le hR v
  have hcoef := (norm_le_pi_norm (fun i => a i / b n i) j).trans (hn a)
  rw [norm_div] at hcoef
  have hprod : ‖a j‖ * ‖(b n j)⁻¹‖ ≤ C * ‖∑ i, a i • branchIntegral r 0 A z (branchLabel r i) n‖ := by
    rw [norm_inv, ← div_eq_mul_inv]
    exact hcoef.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hC.le) (norm_nonneg _))
  calc
    _ ≤ ‖a j‖ * ((n : ℝ) ^ (r - 1) * M * ‖(b n j)⁻¹‖) :=
      mul_le_mul_of_nonneg_left hV (norm_nonneg _)
    _ = ((n : ℝ) ^ (r - 1) * M) * (‖a j‖ * ‖(b n j)⁻¹‖) := by ring
    _ ≤ ((n : ℝ) ^ (r - 1) * M) *
        (C * ‖∑ i, a i • branchIntegral r 0 A z (branchLabel r i) n‖) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by ring


theorem canonical_noncancellation {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z) (b : ℕ) :
    ∃ K > 0, ∀ᶠ n : ℕ in atTop, ∀ a : Fin r → ℂ, ∀ j : Fin r,
      ‖a j‖ * ‖branchIntegral r b A z (branchLabel r j) n‖ ≤
        K * (n : ℝ) ^ (3 * (r - 1)) *
          ‖∑ i, a i • branchIntegral r b A z (branchLabel r i) n‖ := by
  exact noncancellation_recenter hr hA b (branchLabel r)
    (canonical_zeroCenter_noncancellation hr hA hz)

end ThisWork
