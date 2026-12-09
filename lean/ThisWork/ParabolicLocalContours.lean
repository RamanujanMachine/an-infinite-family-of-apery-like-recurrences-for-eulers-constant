module

public import ThisWork.QuadraticPhase
public import ThisWork.CompactParameterTools
public import Neuschel.QuadraticCurves

/-! Uniform local Laplace contours on the same parabolas used for the global
phase bounds. The curved-contour expansion retains the actual Jacobian. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric
open scoped Topology OnePoint

noncomputable def quadraticArc (v t : ℂ) (c : ℂ := 1) : ℂ := t * v - c * t ^ 2

@[simp] theorem quadraticArc_zero (v : ℂ) (c : ℂ := 1) : quadraticArc v 0 c = 0 := by simp [quadraticArc]

theorem continuous_quadraticArc (v : ℂ) (c : ℂ := 1) : Continuous (fun t => quadraticArc v t c) := by
  unfold quadraticArc
  fun_prop

theorem hasDerivAt_quadraticArc (v t : ℂ) (c : ℂ := 1) :
    HasDerivAt (fun u => quadraticArc v u c) (v - c * (2 * t)) t := by
  convert ((hasDerivAt_id t).mul_const v).fun_sub (((hasDerivAt_id t).pow 2).const_mul c) using 1
  · rfl
  · simp

theorem hasDerivAt_scaled_quadraticArc (v : ℂ) (d u : ℝ) (c : ℂ := 1) :
    HasDerivAt (fun t : ℝ => quadraticArc v ((t : ℂ) * (d : ℂ)) c)
      ((d : ℂ) * (v - c * (2 * ((u : ℂ) * (d : ℂ))))) u := by
  have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * (d : ℂ)) (d : ℂ) u := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      (Complex.ofRealCLM.hasDerivAt.mul_const (d : ℂ))
  exact Neuschel.hasDerivAt_primitive_comp (f := fun t => v - c * (2 * t))
    (hasDerivAt_quadraticArc v ((u : ℂ) * (d : ℂ)) c) hlin

namespace CompactSaddleFamily

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} {j : ℤ} {ζ : ℂ} {δ : ℝ}
    {equation : ℕ → ℂ → OnePoint ℕ → ℂ}
    (S : CompactSaddleFamily r A z j ζ δ equation)

theorem exists_shift_quadratic_positive {v : ℂ}
    (hpos : 0 < (S.phaseCoefficients 0 ∞ * v ^ 2).re) :
    ∃ N : ℕ, ∀ q : OnePoint ℕ,
      0 < (S.phaseCoefficients 0 (Analytic.parameterShift N q) * v ^ 2).re := by
  have he : ∀ᶠ k : ℕ in atTop, 0 < (S.phaseCoefficients 0 k * v ^ 2).re :=
    ((OnePoint.continuous_iff_from_nat _).mp
      (Complex.continuous_re.comp ((S.continuous_phaseCoefficients 0).mul continuous_const))).eventually
        (lt_mem_nhds hpos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  refine ⟨N, fun q => ?_⟩
  cases q with
  | infty => exact hpos
  | coe k => exact hN (k + N) (Nat.le_add_left N k)

theorem exists_uniform_parabolic_lower_bound {v : ℂ}
    (hpos : 0 < (S.phaseCoefficients 0 ∞ * v ^ 2).re) (c : ℂ := 1) :
    ∃ N : ℕ, ∃ R > 0, ∃ α > 0, ∀ u : ℝ, |u| < R → ∀ q : OnePoint ℕ,
      quadraticArc v u c ∈ ball 0 (δ / 2) ∧
        α * u ^ 2 ≤ (S.phase (quadraticArc v u c) (Analytic.parameterShift N q)).re := by
  obtain ⟨N, hN⟩ := S.exists_shift_quadratic_positive hpos
  have hnear : ∀ᶠ t : ℂ in 𝓝 0, quadraticArc v t c ∈ ball 0 (δ / 2) := by
    apply (continuous_quadraticArc v c).continuousAt.tendsto.eventually
    rw [quadraticArc_zero v c]
    filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos S.radius_pos)] with t ht
    exact ht
  obtain ⟨R₀, hR₀, hmap⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  let H : ℂ → OnePoint ℕ → ℂ := fun t q =>
    S.quadraticFactor (quadraticArc v t c) (Analytic.parameterShift N q) * (v - c * t) ^ 2
  have hg : Continuous (fun w : ℂ × OnePoint ℕ =>
      (quadraticArc v w.1 c, Analytic.parameterShift N w.2)) :=
    ((continuous_quadraticArc v c).comp continuous_fst).prodMk
      ((Analytic.parameterShift N).continuous.comp continuous_snd)
  have hH : ContinuousOn (Function.uncurry H) (ball (0 : ℂ) R₀ ×ˢ univ) :=
    ((S.quadraticFactor_regular).1.comp hg.continuousOn
      (fun w hw => ⟨hmap w.1 hw.1, mem_univ _⟩)).mul (by fun_prop)
  have hcenter : Continuous (fun q => (S.phaseCoefficients 0 (Analytic.parameterShift N q) * v ^ 2).re) :=
    Complex.continuous_re.comp (((S.continuous_phaseCoefficients 0).comp
      (Analytic.parameterShift N).continuous).mul_const _)
  obtain ⟨q₀, _, hmin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty :
    (univ : Set (OnePoint ℕ)).Nonempty) hcenter.continuousOn
  let α := (S.phaseCoefficients 0 (Analytic.parameterShift N q₀) * v ^ 2).re / 2
  have hα : 0 < α := half_pos (hN q₀)
  have hcenter_bound (q : OnePoint ℕ) : α < (H 0 q).re := by
    have h : (S.phaseCoefficients 0 (Analytic.parameterShift N q₀) * v ^ 2).re ≤
        (S.phaseCoefficients 0 (Analytic.parameterShift N q) * v ^ 2).re := hmin (mem_univ q)
    simp only [H, quadraticArc_zero, S.quadraticFactor_center, mul_zero, sub_zero]
    dsimp only [α]
    linarith [hN q₀]
  obtain ⟨R, hR, hsub, hpositive⟩ := Neuschel.exists_uniform_mapsTo_nhds isOpen_ball
    (mem_ball_self hR₀) hH (V := {w : ℂ | α < w.re})
    (isOpen_lt continuous_const Complex.continuous_re) hcenter_bound
  refine ⟨N, R, hR, α, hα, fun u hu q => ?_⟩
  have hut : (u : ℂ) ∈ ball 0 R := by simpa only [mem_ball, dist_zero_right, Complex.norm_real,
    Real.norm_eq_abs] using hu
  refine ⟨hmap u (hsub hut), ?_⟩
  have he : S.phase (quadraticArc v u c) (Analytic.parameterShift N q) =
      (u : ℂ) ^ 2 * H u q := by
    rw [S.phase_eq_quadratic]
    dsimp only [quadraticArc, H]
    ring
  rw [he, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have hp : α < (H (u : ℂ) q).re := hpositive q hut
  nlinarith [sq_nonneg u]

theorem exists_uniform_parabolic_positivity {v : ℂ}
    (hpos : 0 < (S.phaseCoefficients 0 ∞ * v ^ 2).re) (c : ℂ := 1) :
    ∃ N : ℕ, ∃ R > 0, ∀ u : ℝ, |u| < R → u ≠ 0 → ∀ q : OnePoint ℕ,
      quadraticArc v u c ∈ ball 0 (δ / 2) ∧
        0 < (S.phase (quadraticArc v u c) (Analytic.parameterShift N q)).re := by
  obtain ⟨N, R, hR, α, hα, hb⟩ := S.exists_uniform_parabolic_lower_bound hpos c
  refine ⟨N, R, hR, fun u hu hune q => ?_⟩
  exact ⟨(hb u hu q).1, (mul_pos hα (sq_pos_of_ne_zero hune)).trans_le (hb u hu q).2⟩

theorem exists_local_parabolic_models {v : ℂ}
    (hpos : 0 < (S.phaseCoefficients 0 ∞ * v ^ 2).re) (c : ℂ := 1) :
    ∃ N : ℕ, ∃ d > 0, d ≤ 1 / 8 ∧ ∀ e : ℝ, e = 1 ∨ e = -1 →
      Nonempty (Neuschel.LocalContourModel 2 0 (((e * d : ℝ) : ℂ) * v)
        (fun q => S.phaseCoefficients 0 (Analytic.parameterShift N q))
        (fun t q => S.phase t (Analytic.parameterShift N q)) (ball 0 (δ / 2))
        (fun u : ℝ => quadraticArc v ((u : ℂ) * ((e * d : ℝ) : ℂ)) c)) := by
  obtain ⟨N, R, hR, hb⟩ := S.exists_uniform_parabolic_positivity hpos c
  have hv : v ≠ 0 := by intro he; simp [he] at hpos
  let d := min (R / 2) (1 / 8)
  have hd : 0 < d := lt_min (half_pos hR) (by norm_num)
  have hdR : d ≤ R / 2 := min_le_left _ _
  refine ⟨N, d, hd, min_le_right _ _, fun e he => ?_⟩
  have hc : Continuous (fun w : ℂ × OnePoint ℕ => (w.1, Analytic.parameterShift N w.2)) :=
    continuous_fst.prodMk ((Analytic.parameterShift N).continuous.comp continuous_snd)
  have hP := S.continuous_phase.comp
    (s := ball (0 : ℂ) (δ / 2) ×ˢ (univ : Set (OnePoint ℕ)))
    hc.continuousOn (fun w hw => ⟨hw.1, mem_univ _⟩)
  change ContinuousOn (Function.uncurry (fun t q => S.phase t (Analytic.parameterShift N q)))
    (ball (0 : ℂ) (δ / 2) ×ˢ univ) at hP
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have hγ : HasDerivWithinAt
      (fun u : ℝ => quadraticArc v ((u : ℂ) * ((e * d : ℝ) : ℂ)) c)
      (((e * d : ℝ) : ℂ) * v) (Ici 0) 0 := by
    simpa only [Complex.ofReal_zero, zero_mul, mul_zero, sub_zero] using
      (hasDerivAt_scaled_quadraticArc v (e * d) 0 c).hasDerivWithinAt
  apply Neuschel.exists_localContourModel isOpen_ball (mem_ball_self (half_pos S.radius_pos))
    (by decide) hP (fun q => S.differentiableOn_phase (Analytic.parameterShift N q))
    (fun q => S.phase_expansion (Analytic.parameterShift N q))
    (fun q => S.phaseCoefficients_zero_ne (Analytic.parameterShift N q)) hγ (by simp)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero he0 hd.ne')) hv)
  intro u hu q
  have heabs : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
  have hsmall : |e * d * u| < R := by
    rw [abs_mul, abs_mul, heabs, abs_of_pos hd, abs_of_pos hu.1]
    nlinarith [mul_lt_mul_of_pos_left hu.2 hd]
  have harg : (u : ℂ) * ((e * d : ℝ) : ℂ) = ((e * d * u : ℝ) : ℂ) := by
    push_cast
    ring
  simpa only [phase_zero, sub_zero, harg] using
    (hb (e * d * u) hsmall (mul_ne_zero (mul_ne_zero he0 hd.ne') hu.1.ne') q).2

end CompactSaddleFamily
end ThisWork
