module

public import ThisWork.MesoscopicScale
public import ThisWork.LateralKernel

/-! Uniform estimates for the periodic multiplier on the two displaced
banks. Constants depend on the rank, never on the real coordinate. -/

@[expose] public section
namespace ThisWork

open Filter
open scoped Topology

theorem norm_inv_one_sub_le {q : ℂ} (hq : ‖q‖ ≤ 1 / 2) : ‖(1 - q)⁻¹‖ ≤ 2 := by
  have hl : 1 / 2 ≤ ‖1 - q‖ := by
    have h := norm_sub_norm_le (1 : ℂ) q
    norm_num at h
    linarith
  rw [norm_inv]
  exact (inv_le_comm₀ (by positivity) (by linarith)).mpr (by linarith)

theorem norm_inv_one_sub_error_le {q : ℂ} (hq : ‖q‖ ≤ 1 / 2) :
    ‖(1 - q)⁻¹ - 1‖ ≤ 2 * ‖q‖ := by
  have hne : 1 - q ≠ 0 := by
    intro he
    have : q = 1 := (sub_eq_zero.mp he).symm
    norm_num [this] at hq
  have he : (1 - q)⁻¹ - 1 = q * (1 - q)⁻¹ := by field_simp; ring
  rw [he, norm_mul]
  nlinarith [norm_inv_one_sub_le hq, norm_nonneg q]

private theorem norm_pow_sub_one_le (a : ℂ) (ha : ‖a‖ ≤ 2) (r : ℕ) :
    ‖a ^ r - 1‖ ≤ (3 : ℝ) ^ r * ‖a - 1‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he : a ^ (r + 1) - 1 = a * (a ^ r - 1) + (a - 1) := by ring
    rw [he]
    calc
      _ ≤ ‖a‖ * ‖a ^ r - 1‖ + ‖a - 1‖ := by simpa [norm_mul] using norm_add_le (a * (a ^ r - 1)) (a - 1)
      _ ≤ 2 * ((3 : ℝ) ^ r * ‖a - 1‖) + ‖a - 1‖ := by gcongr
      _ ≤ 3 ^ (r + 1) * ‖a - 1‖ := by
        rw [pow_succ]
        nlinarith [one_le_pow₀ (n := r) (by norm_num : (1 : ℝ) ≤ 3), norm_nonneg (a - 1)]

/-- Lower-bank periodic error, uniform in the horizontal coordinate. -/
theorem lateral_multiplier_error_le (r : ℕ) {q : ℂ} (hq : ‖q‖ ≤ 1 / 2) :
    ‖((1 - q)⁻¹) ^ r - 1‖ ≤ (2 * (3 : ℝ) ^ r) * ‖q‖ := by
  calc
    _ ≤ (3 : ℝ) ^ r * ‖(1 - q)⁻¹ - 1‖ := norm_pow_sub_one_le _ (norm_inv_one_sub_le hq) r
    _ ≤ (3 : ℝ) ^ r * (2 * ‖q‖) := by gcongr; exact norm_inv_one_sub_error_le hq
    _ = _ := by ring

/-- Upper-bank suppression expressed using the small lower-bank variable. -/
theorem lateral_upper_multiplier_le (r : ℕ) {q : ℂ} (hq : ‖q‖ ≤ 1 / 2) (hne : q ≠ 0) :
    ‖((1 - q⁻¹)⁻¹) ^ r‖ ≤ (2 * ‖q‖) ^ r := by
  have he : (1 - q⁻¹)⁻¹ = -q * (1 - q)⁻¹ := by
    have hh : 1 - q⁻¹ = -(1 - q) / q := by
      field_simp [hne]
      ring
    rw [hh, inv_div, div_eq_mul_inv, inv_neg]
    ring
  rw [norm_pow, he, norm_mul, norm_neg]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ ‖q‖ * 2 := mul_le_mul_of_nonneg_left (norm_inv_one_sub_le hq) (norm_nonneg _)
    _ = _ := by ring

theorem mesoscopic_lower_multiplier_error {r : ℕ} (hr : 1 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ,
      ‖((1 - lateralVariable ((u : ℂ) - (mesoscopicHeight r n : ℂ) * Complex.I))⁻¹) ^ r - 1‖ ≤
        (2 * (3 : ℝ) ^ r) * Real.exp (-2 * Real.pi * mesoscopicHeight r n) := by
  have hb := (mesoscopic_periodic_error hr).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hb] with n hn u
  have he : ‖lateralVariable ((u : ℂ) - (mesoscopicHeight r n : ℂ) * Complex.I)‖ =
      Real.exp (-2 * Real.pi * mesoscopicHeight r n) := by
    rw [norm_lateralVariable]
    congr 1
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      Complex.ofReal_re, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub]
    ring
  calc
    _ ≤ (2 * (3 : ℝ) ^ r) * ‖lateralVariable ((u : ℂ) - (mesoscopicHeight r n : ℂ) * Complex.I)‖ :=
      lateral_multiplier_error_le r (by rw [he]; exact hn.le)
    _ = _ := by rw [he]

end ThisWork
