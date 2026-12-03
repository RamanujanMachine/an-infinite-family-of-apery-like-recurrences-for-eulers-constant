module

public import ThisWork.GrowthRates
public import ThisWork.Phase

/-! Quantitative separation, retaining the full nearest-root exponential gap. -/

@[expose] public section
namespace ThisWork

open Set Filter Asymptotics
open scoped Topology

/-- An explicit exponential ratio bound, including eventual nonvanishing. -/
def HasSeparationBound {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    (r : ℕ) (δ : ℝ) (v : ℕ → V) (w : ℕ → W) : Prop :=
  ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop, w n ≠ 0 ∧
    ‖v n‖ / ‖w n‖ ≤ Real.exp (-δ * largeScale r n +
      C * (largeScale r n * smallParameter r n))

/-- A polynomial loss in a coefficient estimate is absorbed at the error scale. -/
theorem quantitative_separation_of_coefficient_bound
    {V W U : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup U]
    {r : ℕ} (hr : 3 ≤ r) {s : ℕ → ℝ} {a b : ℝ}
    {v : ℕ → V} {w : ℕ → W} {u : ℕ → U}
    (hv : HasLogNormGrowth r s a v) (hu : HasLogNormGrowth r s b u)
    {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (p : ℕ)
    (hb : ∀ᶠ n : ℕ in atTop, c * ‖u n‖ ≤ K * (n : ℝ) ^ p * ‖w n‖) :
    HasSeparationBound r (b - a) v w := by
  obtain ⟨B, hB, hv⟩ := hv
  obtain ⟨D, hD, hu⟩ := hu
  refine ⟨B + D + |Real.log K| + |Real.log c| + p * (2 * ((r : ℝ) + 1)),
    by positivity, ?_⟩
  filter_upwards [hv, hu, hb, eventually_ge_atTop (1 : ℕ)] with n hnV hnU hn hn1
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hw : 0 < ‖w n‖ := by
    by_contra! hz
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ K * (n : ℝ) ^ p by positivity) hz
    exact (not_le_of_gt (mul_pos hc hnU.1)) (hn.trans hh)
  refine ⟨norm_pos_iff.mp hw, ?_⟩
  have hl := Real.log_le_log (mul_pos hc hnU.1) hn
  rw [Real.log_mul hc.ne' hnU.1.ne',
    Real.log_mul (mul_pos hK (pow_pos hnR p)).ne' hw.ne',
    Real.log_mul hK.ne' (pow_pos hnR p).ne', Real.log_pow] at hl
  have hE := one_le_errorScale hr hn1
  have hlog := one_add_log_nat_le_errorScale hr hn1
  have hconst : Real.log K - Real.log c ≤
      (|Real.log K| + |Real.log c|) * (largeScale r n * smallParameter r n) := by
    have h := mul_le_mul_of_nonneg_left hE (add_nonneg (abs_nonneg (Real.log K)) (abs_nonneg (Real.log c)))
    nlinarith [le_abs_self (Real.log K), neg_le_abs (Real.log c)]
  have hp : (p : ℝ) * Real.log (n : ℝ) ≤
      (p * (2 * ((r : ℝ) + 1))) * (largeScale r n * smallParameter r n) := by
    have h := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
    nlinarith
  rw [show ‖v n‖ / ‖w n‖ = Real.exp (Real.log ‖v n‖ - Real.log ‖w n‖) by
    rw [Real.exp_sub, Real.exp_log hnV.1, Real.exp_log hw]]
  apply Real.exp_le_exp.mpr
  have hvu := (abs_le.mp hnV.2).2
  have hul := (abs_le.mp hnU.2).1
  nlinarith

/-- The nearest nontrivial root controls all Fourier directions, including `-1`. -/
theorem rho_re_le_cos_of_fourier_label {r : ℕ} (hr : 3 ≤ r) {j : ℤ} {θ : ℝ}
    (hθ : θ ∈ Icc (-Real.pi) Real.pi)
    (hj : (r : ℝ) * θ = -2 * Real.pi * j) (hj0 : j ≠ 0) :
    (Phase.rho θ).re ≤ Real.cos (2 * Real.pi / r) := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hjabs : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj0
  have habs := congrArg abs hj
  simp only [abs_mul, abs_of_pos hrR, abs_neg, abs_of_pos Real.pi_pos,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at habs
  have hangle : 2 * Real.pi / r ≤ |θ| := by
    apply (div_le_iff₀ hrR).mpr
    nlinarith [mul_le_mul_of_nonneg_left hjabs (show 0 ≤ 2 * Real.pi by positivity)]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ 2 * Real.pi / (r : ℝ) by positivity)
    (show |θ| ≤ Real.pi from (abs_le.mpr ⟨hθ.1, hθ.2⟩)) hangle
  simpa [Phase.rho, Complex.exp_re, Real.cos_abs] using hcos

/-- The worst-case exponential separation from the nonrecessive subspace. -/
noncomputable def separationRate (r : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ) : ℝ :=
  r * saddleScale r A z * (1 - Real.cos (2 * Real.pi / r))

theorem separationRate_pos {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z) :
    0 < separationRate r A z := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hangle : 2 * Real.pi / (r : ℝ) ≤ Real.pi := by
    apply (div_le_iff₀ hrR).mpr
    have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [Real.pi_pos]
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) hangle
    (show 0 < 2 * Real.pi / (r : ℝ) by positivity)
  simp only [Real.cos_zero] at hc
  exact mul_pos (mul_pos hrR (saddleScale_pos hA hz)) (sub_pos.mpr hc)

theorem HasSeparationBound.weaken {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W]
    {r : ℕ} {δ ε : ℝ} {v : ℕ → V} {w : ℕ → W}
    (h : HasSeparationBound r δ v w) (hle : ε ≤ δ) : HasSeparationBound r ε v w := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, hb.mono (fun n hn => ⟨hn.1, hn.2.trans ?_⟩)⟩
  apply Real.exp_le_exp.mpr
  have hR : 0 ≤ largeScale r n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  nlinarith [mul_le_mul_of_nonneg_right hle hR]

theorem HasSeparationBound.stronglyRecessive {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W]
    {r : ℕ} (hr : 1 < r) {δ : ℝ} (hδ : 0 < δ) {v : ℕ → V} {w : ℕ → W}
    (h : HasSeparationBound r δ v w) :
    (∀ᶠ n : ℕ in atTop, w n ≠ 0) ∧
      ∀ N : ℕ, Tendsto (fun n : ℕ => (n : ℝ) ^ N * (‖v n‖ / ‖w n‖)) atTop (𝓝 0) := by
  obtain ⟨C, _, hb⟩ := h
  refine ⟨hb.mono (fun _ hn => hn.1), fun N => ?_⟩
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _
    (tendsto_nat_pow_mul_exp_gap hr hδ C N)
  filter_upwards [hb] with n hn
  exact mul_le_mul_of_nonneg_left hn.2 (pow_nonneg (Nat.cast_nonneg n) N)

end ThisWork
