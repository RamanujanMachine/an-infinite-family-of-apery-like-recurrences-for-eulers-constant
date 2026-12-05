module

public import ThisWork.ExponentialIntegralTools

/-! Polynomial moment weights preserve an exponential tail, with an
explicit majorant in the original, unscaled integration variable. -/

@[expose] public section
namespace ThisWork.Analytic

open Set

theorem pow_le_base_pow_mul_exp {T t : ℝ} (hT : 1 ≤ T) (ht : T ≤ t) (k : ℕ) :
    t ^ k ≤ T ^ k * Real.exp ((k : ℝ) * (t - T)) := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hbase : t ≤ T * Real.exp (t - T) := by
    have h := Real.add_one_le_exp (t - T)
    have hd : 0 ≤ t - T := sub_nonneg.mpr ht
    nlinarith [mul_le_mul_of_nonneg_left h hT0.le, mul_nonneg (sub_nonneg.mpr hT) hd]
  calc
    _ ≤ (T * Real.exp (t - T)) ^ k := pow_le_pow_left₀ (hT0.le.trans ht) hbase k
    _ = _ := by rw [mul_pow, Real.exp_nat_mul]

theorem scaled_polynomial_tail_bound (F : ℂ → ℂ) {R T M : ℝ}
    (hR : 1 ≤ R) (hT : 1 ≤ T) (k : ℕ)
    (hanchor : ‖F (-(R : ℂ) * (T : ℂ))‖ ≤ M)
    (htail : ∀ t : ℝ, T ≤ t → ‖F (-(R : ℂ) * (t : ℂ))‖ ≤
      ‖F (-(R : ℂ) * (T : ℂ))‖ * Real.exp (-((k : ℝ) + 1) * R * (t - T))) :
    ∀ x : ℝ, x ≤ -(R * T) →
      ‖((x : ℂ) / (R : ℂ)) ^ k * F x‖ ≤ T ^ k * M * Real.exp (x + R * T) := by
  intro x hx
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let t := -x / R
  have ht : T ≤ t := (le_div_iff₀ hR0).mpr (by nlinarith)
  have hx0 : x < 0 := by nlinarith
  have hid : -(R : ℂ) * (t : ℂ) = (x : ℂ) := by
    dsimp only [t]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hR0.ne']
  have hw : ‖(x : ℂ) / (R : ℂ)‖ = t := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx0, Complex.norm_of_nonneg hR0.le]
  have hFn := htail t ht
  rw [hid] at hFn
  have hp := pow_le_base_pow_mul_exp hT ht k
  have hM : 0 ≤ M := (norm_nonneg _).trans hanchor
  rw [norm_mul, norm_pow, hw]
  calc
    _ ≤ (T ^ k * Real.exp ((k : ℝ) * (t - T))) *
        (‖F (-(R : ℂ) * (T : ℂ))‖ * Real.exp (-((k : ℝ) + 1) * R * (t - T))) :=
      mul_le_mul hp hFn (norm_nonneg _) (by positivity)
    _ = (T ^ k * ‖F (-(R : ℂ) * (T : ℂ))‖) *
        Real.exp (((k : ℝ) * (t - T)) - ((k : ℝ) + 1) * R * (t - T)) := by
      rw [mul_mul_mul_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ (T ^ k * ‖F (-(R : ℂ) * (T : ℂ))‖) * Real.exp (-R * (t - T)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hR),
        mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hR)) (sub_nonneg.mpr ht)]
    _ ≤ T ^ k * M * Real.exp (-R * (t - T)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hanchor (by positivity)) (Real.exp_pos _).le
    _ = _ := by
      congr 2
      dsimp only [t]
      field_simp
      ring

end ThisWork.Analytic
