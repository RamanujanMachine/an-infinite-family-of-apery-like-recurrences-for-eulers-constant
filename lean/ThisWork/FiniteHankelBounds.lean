module

public import ThisWork.HankelCompactGamma
public import ThisWork.CompactKernelBounds

/-! Uniform bounds on the finite pieces of the widened original Hankel
contour. The bound grows only exponentially in its mesoscopic height. -/

@[expose] public section
namespace ThisWork

open Set Filter
open scoped Topology

theorem upperGamma_exp_norm_le_real {r : ℕ} {A : Fin (r - 1) → ℝ}
    (hA : ∀ i, 0 < A i) (b : ℕ) (z : ℝ) (n : ℕ) {x : ℂ} (hx : x.re < 1) :
    ‖(∏ i, Complex.Gamma ((A i : ℂ) * n - x + 1)) *
      Complex.exp ((Real.log z : ℂ) * ((b : ℂ) * n - x))‖ ≤
    ‖(∏ i, Complex.Gamma ((A i : ℂ) * n - (x.re : ℂ) + 1)) *
      Complex.exp ((Real.log z : ℂ) * ((b : ℂ) * n - (x.re : ℂ)))‖ := by
  rw [norm_mul, norm_mul]
  apply mul_le_mul (Analytic.upperGamma_norm_le_real_product hA n hx) (le_of_eq ?_)
    (norm_nonneg _) (norm_nonneg _)
  simp only [Complex.norm_exp, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul, sub_zero]

theorem finiteHankel_scaled_power_le {R : ℝ} (hR : 1 ≤ R) (k : ℕ) {x : ℂ}
    (hx : x.re ∈ Icc (-1 : ℝ) (1 / 2)) :
    ‖x / (R : ℂ)‖ ^ k ≤ Real.exp ((k : ℝ) * |x.im|) := by
  have hnorm : ‖x‖ ≤ 1 + |x.im| := by
    apply (Complex.norm_le_abs_re_add_abs_im x).trans
    have hre : |x.re| ≤ 1 := abs_le.mpr ⟨hx.1, by linarith [hx.2]⟩
    linarith
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hxR : ‖x / (R : ℂ)‖ ≤ 1 + |x.im| := by
    rw [norm_div, Complex.norm_of_nonneg hR0]
    exact (div_le_self (norm_nonneg _) hR).trans hnorm
  calc
    _ ≤ (Real.exp |x.im|)^k := pow_le_pow_left₀ (norm_nonneg _)
      (hxR.trans (by linarith [Real.add_one_le_exp |x.im|])) k
    _ = _ := (Real.exp_nat_mul _ _).symm

theorem uniform_kernel_finiteHankel_bound {r : ℕ} (hr : 0 < r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b : ℕ) (j : ℤ) :
    ∃ B ≥ 0, ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℂ,
      x.re ∈ Icc (-1 : ℝ) (1 / 2) → (1 ≤ |x.im| ∨ x.re = 1 / 2) →
      ‖kernel r b A z j n x‖ ≤ B * commonScale r b A z n *
        Real.exp (C * (1 + Real.log (n : ℝ)) + (2 * Real.pi * |(j : ℝ)|) * |x.im|) := by
  obtain ⟨B, hB, hgamma⟩ := Analytic.uniform_Gamma_finiteHankel
  obtain ⟨C, hC, hb⟩ := uniform_upperGamma_weighted_fixed_bound hr hA hz
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1) b
  refine ⟨B^r * Real.exp |Real.log z|, by positivity, C, hC, ?_⟩
  filter_upwards [hb] with n hn x hx hsafe
  have hxnorm : ‖(x.re : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨hx.1, by linarith [hx.2]⟩
  have hu := (upperGamma_exp_norm_le_real hA b z n (by linarith [hx.2])).trans
    (by simpa only [one_mul, mul_one, norm_one] using hn (x.re : ℂ) hxnorm 1 (by simp))
  have hfourier : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * x)‖ ≤
      Real.exp ((2 * Real.pi * |(j : ℝ)|) * |x.im|) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hh : -((j : ℝ) * x.im) ≤ |(j : ℝ)| * |x.im| := by
      simpa only [abs_mul] using neg_le_abs ((j : ℝ) * x.im)
    norm_num [Complex.mul_re, Complex.mul_im]
    nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * Real.pi)]
  have he : kernel r b A z j n x = Complex.Gamma x ^ r *
      ((∏ i, Complex.Gamma ((A i : ℂ) * n - x + 1)) *
        Complex.exp ((Real.log z : ℂ) * ((b : ℂ) * n - x))) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * x) := by unfold kernel; ring
  have hs := (commonScale_pos hA hz b n).le
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  rw [he, norm_mul, norm_mul, norm_pow]
  apply (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hgamma x hx hsafe) r)
    hu (norm_nonneg _) (by positivity)) hfourier (norm_nonneg _) (by positivity)).trans_eq
  rw [Real.exp_add]
  ring

theorem uniform_scaled_kernel_finiteHankel_bound {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) (j : ℤ) :
    ∃ B ≥ 0, ∃ C ≥ 0, ∃ E ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℂ,
      x.re ∈ Icc (-1 : ℝ) (1 / 2) → (1 ≤ |x.im| ∨ x.re = 1 / 2) →
      ‖(x / (largeScale r n : ℂ))^k * kernel r b A z j n x‖ ≤ B * commonScale r b A z n *
        Real.exp (C * (1 + Real.log (n : ℝ)) + E * |x.im|) := by
  obtain ⟨B, hB, C, hC, hb⟩ := uniform_kernel_finiteHankel_bound (by omega : 0 < r) hA hz b j
  refine ⟨B, hB, C, hC, (k : ℝ) + 2 * Real.pi * |(j : ℝ)|, by positivity, ?_⟩
  filter_upwards [hb, (largeScale_tendsto (by omega : 1 < r)).eventually (eventually_ge_atTop (1 : ℝ))]
    with n hn hR x hx hsafe
  have hs := (commonScale_pos hA hz b n).le
  rw [norm_mul, norm_pow]
  apply (mul_le_mul (finiteHankel_scaled_power_le hR k hx) (hn x hx hsafe)
    (norm_nonneg _) (Real.exp_pos _).le).trans_eq
  rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  congr 2
  ring

end ThisWork
