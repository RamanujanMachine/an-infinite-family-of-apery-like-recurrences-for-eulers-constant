module

public import ThisWork.Definitions

/-! The limiting logarithmic phase in arbitrary rank, parametrized by the
saddle angle. The angle is kept in the open principal-log interval. -/

@[expose] public section
namespace ThisWork.Phase

open Set

noncomputable def rho (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

noncomputable def equation (r : ℕ) (θ c : ℝ) (s : ℂ) : ℂ :=
  (r : ℂ) * (Complex.log (s / (c : ℂ)) - (θ : ℂ) * Complex.I)

noncomputable def phase (r : ℕ) (θ c : ℝ) (s : ℂ) : ℂ :=
  s * (equation r θ c s - r)

theorem log_rho {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    Complex.log (rho θ) = (θ : ℂ) * Complex.I := by
  apply Complex.log_exp
  · simpa using hθ.1
  · simpa using hθ.2.le

theorem rho_mem_slitPlane {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    rho θ ∈ Complex.slitPlane := by
  have harg : Complex.arg (rho θ) = θ := by
    rw [← Complex.log_im, log_rho hθ]
    simp
  exact Complex.mem_slitPlane_iff_arg.mpr
    ⟨by rw [harg]; exact hθ.2.ne, Complex.exp_ne_zero _⟩

theorem equation_saddle (r : ℕ) {θ c : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) (hc : 0 < c) :
    equation r θ c ((c : ℂ) * rho θ) = 0 := by
  rw [equation, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hc.ne'), log_rho hθ]
  ring

theorem hasDerivAt_equation (r : ℕ) (θ : ℝ) {c : ℝ} (hc : 0 < c) {s : ℂ}
    (hs : s / (c : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (equation r θ c) ((r : ℂ) / s) s := by
  convert ((ThisWork.hasDerivAt_log_scale hc hs).sub_const
    ((θ : ℂ) * Complex.I)).const_mul (r : ℂ) using 1
  · rfl
  · simp only [mul_one_div]

theorem hasDerivAt_phase (r : ℕ) (θ : ℝ) {c : ℝ} (hc : 0 < c) {s : ℂ}
    (hs : s / (c : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (phase r θ c) (equation r θ c s) s := by
  have h := (hasDerivAt_id s).mul ((hasDerivAt_equation r θ hc hs).sub_const (r : ℂ))
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  convert h using 1
  · rfl
  · simp only [one_mul, id_eq, mul_div_cancel₀ _ hs0, sub_add_cancel]


end ThisWork.Phase
