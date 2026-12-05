module

public import ThisWork.OriginalMomentLimits
public import ThisWork.Noncancellation

/-! Polynomial conditioning of the arbitrary-rank power-moment coordinates. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric
open scoped Topology

theorem norm_powerMomentTransform_le {r n : ℕ} (hR : 1 ≤ largeScale r n) (v : Fin r → ℂ) :
    ‖powerMomentTransform r n v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro k
  change ‖((-(largeScale r n : ℂ)) ^ k.val)⁻¹ * v k‖ ≤ ‖v‖
  rw [norm_mul, norm_inv, norm_pow, norm_neg, Complex.norm_of_nonneg (by linarith : 0 ≤ largeScale r n)]
  have hp : 1 ≤ largeScale r n ^ k.val := one_le_pow₀ hR
  have hi : (largeScale r n ^ k.val)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  exact (mul_le_of_le_one_left (norm_nonneg _) hi).trans (norm_le_pi_norm v k)

theorem norm_vector_le_of_normalized_power_moments {r n : ℕ} (hr : 0 < r) (hn : 1 ≤ n)
    (hR : 1 ≤ largeScale r n) {M : ℝ} (hM : 0 ≤ M) {a : ℂ} (ha : a ≠ 0)
    (v : Fin r → ℂ) (hv : ∀ k, ‖a * powerMomentTransform r n v k‖ ≤ M) :
    ‖v‖ ≤ (n : ℝ) ^ (r - 1) * M * ‖a⁻¹‖ := by
  have hR0 : 0 < largeScale r n := zero_lt_one.trans_le hR
  have hRn : largeScale r n ≤ (n : ℝ) := Real.rpow_le_self_of_one_le
    (by exact_mod_cast hn) (by linarith [div_nonneg zero_le_one (Nat.cast_nonneg r : (0 : ℝ) ≤ r)] : 1 - 1 / (r : ℝ) ≤ 1)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  have hp0 : (-(largeScale r n : ℂ)) ^ k.val ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hR0.ne'))
  have hid : v k = a⁻¹ * (-(largeScale r n : ℂ)) ^ k.val * (a * powerMomentTransform r n v k) := by
    change _ = a⁻¹ * (-(largeScale r n : ℂ)) ^ k.val *
      (a * (((-(largeScale r n : ℂ)) ^ k.val)⁻¹ * v k))
    field_simp [ha, hp0]
  have hpow : largeScale r n ^ k.val ≤ (n : ℝ) ^ (r - 1) :=
    (pow_le_pow_right₀ hR (by omega : k.val ≤ r - 1)).trans
      (pow_le_pow_left₀ hR0.le hRn (r - 1))
  rw [hid, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_of_nonneg hR0.le]
  calc
    _ ≤ (‖a⁻¹‖ * (n : ℝ) ^ (r - 1)) * M := mul_le_mul
      (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) (hv k) (norm_nonneg _) (by positivity)
    _ = _ := by ring

noncomputable def firstPowerMomentTransform {r d : ℕ} (hd : d ≤ r) (n : ℕ) :
    (Fin r → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
  LinearMap.pi (fun k => (LinearMap.proj (k.castLE hd)).comp (powerMomentTransform r n))

theorem norm_firstPowerMomentTransform_le {r d n : ℕ} (hd : d ≤ r)
    (hR : 1 ≤ largeScale r n) (v : Fin r → ℂ) :
    ‖firstPowerMomentTransform hd n v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro k
  exact (norm_le_pi_norm (powerMomentTransform r n v) (k.castLE hd)).trans
    (norm_powerMomentTransform_le hR v)

/-- Normalized power moments give a uniform polynomial lower bound on
any saddle subspace, including collections smaller than the ambient rank. -/
theorem powerMoment_noncancellation {r d : ℕ} (hr : 3 ≤ r) (hd : d ≤ r)
    {ζ : Fin d → ℂ} (hζ : Function.Injective ζ) {V : Fin d → ℕ → Fin r → ℂ}
    (b : ℕ → Fin d → ℂ) (hb : ∀ᶠ n : ℕ in atTop, ∀ i, b n i ≠ 0)
    (hmoments : ∀ i k, Tendsto (fun n => b n i * powerMomentTransform r n (V i n) k)
      atTop (𝓝 (ζ i ^ k.val))) :
    ∃ K > 0, ∀ᶠ n : ℕ in atTop, ∀ a : Fin d → ℂ, ∀ j : Fin d,
      ‖a j‖ * ‖V j n‖ ≤ K * (n : ℝ) ^ (r - 1) * ‖∑ i, a i • V i n‖ := by
  classical
  let T (n : ℕ) := (firstPowerMomentTransform hd n).toContinuousLinearMap
  obtain ⟨C, hC, hnc⟩ := Analytic.eventually_noncancellation_of_normalized_moments hζ T b hb
    (fun i k => hmoments i (k.castLE hd))
  let L : Fin d → Fin r → ℂ := fun i k => (ζ i) ^ k.val
  have hconv : Tendsto (fun n => fun i k => b n i * powerMomentTransform r n
      (V i n) k) atTop (𝓝 L) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr
      (hmoments i))
  let M := ‖L‖ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨M * C, by positivity, ?_⟩
  filter_upwards [hnc, hb, hconv.norm.eventually_lt_const (lt_add_one ‖L‖),
    (largeScale_tendsto (show 1 < r by omega)).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with n hn hbn hnm hR hn1 a j
  have hcomponents (k : Fin r) :
      ‖b n j * powerMomentTransform r n (V j n) k‖ ≤ M :=
    (norm_le_pi_norm _ k).trans ((norm_le_pi_norm _ j).trans hnm.le)
  have hV := norm_vector_le_of_normalized_power_moments (by omega : 0 < r) hn1 hR
    hM.le (hbn j) (V j n) hcomponents
  have hT : ‖T n‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa only [T, LinearMap.coe_toContinuousLinearMap', one_mul] using
      norm_firstPowerMomentTransform_le hd hR v
  have hcoef := (norm_le_pi_norm (fun i => a i / b n i) j).trans (hn a)
  rw [norm_div] at hcoef
  have hprod : ‖a j‖ * ‖(b n j)⁻¹‖ ≤ C * ‖∑ i, a i • V i n‖ := by
    rw [norm_inv, ← div_eq_mul_inv]
    exact hcoef.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hC.le) (norm_nonneg _))
  calc
    _ ≤ ‖a j‖ * ((n : ℝ) ^ (r - 1) * M * ‖(b n j)⁻¹‖) :=
      mul_le_mul_of_nonneg_left hV (norm_nonneg _)
    _ = ((n : ℝ) ^ (r - 1) * M) * (‖a j‖ * ‖(b n j)⁻¹‖) := by ring
    _ ≤ ((n : ℝ) ^ (r - 1) * M) *
        (C * ‖∑ i, a i • V i n‖) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by ring

end ThisWork
