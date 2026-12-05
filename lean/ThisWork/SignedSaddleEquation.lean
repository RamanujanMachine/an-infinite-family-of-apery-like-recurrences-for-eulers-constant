module

public import ThisWork.SignedGammaKernel
public import ThisWork.ImaginaryDigamma
public import ThisWork.AffineDigamma

/-! A single saddle equation, logarithmic phase, and quantitative
approximation for both signed-Gamma charts. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric
open scoped Topology

noncomputable def signedSaddleEquation (ε : ℤ) (r : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ)
    (j : ℤ) (n : ℕ) (s : ℂ) : ℂ :=
  (r : ℂ) * Complex.digamma (gammaArgument ε ((largeScale r n : ℂ) * s)) -
    (∑ i, Complex.digamma ((A i : ℂ) * n - (largeScale r n : ℂ) * s + 1)) +
    2 * (Real.pi : ℂ) * Complex.I * j - (Real.log z : ℂ)

noncomputable def signedLimit (ε : ℤ) (r : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ)
    (j : ℤ) (s : ℂ) : ℂ :=
  (r : ℂ) * Complex.log ((ε : ℂ) * s) - (∑ i, (Real.log (A i) : ℂ)) +
    2 * (Real.pi : ℂ) * Complex.I * j - (Real.log z : ℂ)

noncomputable def signedPhase (ε : ℤ) (r : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ)
    (j : ℤ) (s : ℂ) : ℂ := s * (signedLimit ε r A z j s - r)

theorem signedSaddleEquation_eq_logDeriv {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {r : ℕ} {A : Fin (r - 1) → ℝ} (b : ℕ) (z : ℝ) (j : ℤ) (n : ℕ) {s : ℂ}
    (hs : (largeScale r n : ℂ) * s ∈ signedKernelDomain ε r A n) :
    signedSaddleEquation ε r A z j n s =
      logDeriv (signedKernel ε r b A z j n) ((largeScale r n : ℂ) * s) := by
  simpa only [signedSaddleEquation] using (logDeriv_signedKernel hε b z j n hs.1 hs.2).symm

theorem differentiableOn_signedSaddleEquation {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (r : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ) (j : ℤ) (n : ℕ) :
    DifferentiableOn ℂ (signedSaddleEquation ε r A z j n)
      {s : ℂ | (largeScale r n : ℂ) * s ∈ signedKernelDomain ε r A n} := by
  have hf : DifferentiableOn ℂ (signedKernel ε r 0 A z j n) (signedKernelDomain ε r A n) :=
    fun x hx => (differentiableAt_signedKernel 0 z j n hx.1 hx.2).differentiableWithinAt
  have hlog : DifferentiableOn ℂ (logDeriv (signedKernel ε r 0 A z j n)) (signedKernelDomain ε r A n) := by
    convert (hf.deriv (isOpen_signedKernelDomain ε r A n)).div hf
      (fun x hx => signedKernel_ne_zero 0 z j n hx.1 hx.2) using 1
    rfl
  have ht := hlog.comp (show DifferentiableOn ℂ (fun s : ℂ => (largeScale r n : ℂ) * s)
      {s : ℂ | (largeScale r n : ℂ) * s ∈ signedKernelDomain ε r A n} by fun_prop) (fun _ hs => hs)
  apply ht.congr
  intro s hs
  exact signedSaddleEquation_eq_logDeriv hε 0 z j n hs

theorem logDeriv_scaled_signedKernel {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {r : ℕ} {A : Fin (r - 1) → ℝ} (b : ℕ) (z : ℝ) (j : ℤ) (n : ℕ) {s : ℂ}
    (hs : (largeScale r n : ℂ) * s ∈ signedKernelDomain ε r A n) :
    logDeriv (fun t => signedKernel ε r b A z j n ((largeScale r n : ℂ) * t)) s =
      (largeScale r n : ℂ) * signedSaddleEquation ε r A z j n s := by
  have hscale : HasDerivAt (fun t : ℂ => (largeScale r n : ℂ) * t) (largeScale r n : ℂ) s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (largeScale r n : ℂ)
  rw [logDeriv_fun_comp (differentiableAt_signedKernel b z j n hs.1 hs.2) hscale.differentiableAt,
    ← signedSaddleEquation_eq_logDeriv hε b z j n hs, hscale.deriv, mul_comm]

theorem hasDerivAt_signedLimit (ε : ℤ) (r : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ) (j : ℤ)
    {s : ℂ} (hs : (ε : ℂ) * s ∈ Complex.slitPlane) :
    HasDerivAt (signedLimit ε r A z j) ((r : ℂ) / s) s := by
  have he : (ε : ℂ) ≠ 0 := (mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero hs)).1
  convert (((((Complex.hasDerivAt_log hs).comp s
    ((hasDerivAt_id s).const_mul (ε : ℂ))).const_mul (r : ℂ)).sub_const
      (∑ i, (Real.log (A i) : ℂ))).add_const
        (2 * (Real.pi : ℂ) * Complex.I * j)).sub_const (Real.log z : ℂ) using 1
  · rfl
  · field_simp

theorem hasDerivAt_signedPhase (ε : ℤ) (r : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ) (j : ℤ)
    {s : ℂ} (hs : (ε : ℂ) * s ∈ Complex.slitPlane) :
    HasDerivAt (signedPhase ε r A z j) (signedLimit ε r A z j s) s := by
  have hs0 := (mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero hs)).2
  convert (hasDerivAt_id s).mul ((hasDerivAt_signedLimit ε r A z j hs).sub_const (r : ℂ)) using 1
  · rfl
  · simp only [one_mul, id_eq, mul_div_cancel₀ _ hs0, sub_add_cancel]

theorem signedSaddleEquation_sub_limit {ε : ℤ} (hε : ε ≠ 0) {r : ℕ} (hr : 0 < r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (z : ℝ) (j : ℤ)
    {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : s ≠ 0) :
    signedSaddleEquation ε r A z j n s - signedLimit ε r A z j s =
      (r : ℂ) * (Complex.digamma (gammaArgument ε ((largeScale r n : ℂ) * s)) -
        Complex.log ((largeScale r n : ℂ) * ((ε : ℂ) * s))) -
      ∑ i, (Complex.digamma ((A i : ℂ) * n - (largeScale r n : ℂ) * s + 1) -
        Complex.log ((A i * n : ℝ) : ℂ)) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hR : 0 < largeScale r n := Real.rpow_pos_of_pos hnR _
  have hlogR : (r : ℂ) * (Real.log (largeScale r n) : ℂ) =
      (((r : ℝ) - 1 : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ) := by
    exact_mod_cast log_largeScale hr hn
  have hi (i : Fin (r - 1)) : Complex.log ((A i * n : ℝ) : ℂ) =
      (Real.log (A i) : ℂ) + (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log (mul_pos (hA i) hnR).le,
      Real.log_mul (hA i).ne' hnR.ne', Complex.ofReal_add]
  have hsum : (∑ i, Complex.log ((A i * n : ℝ) : ℂ)) =
      (∑ i, (Real.log (A i) : ℂ)) + ((r - 1 : ℕ) : ℂ) * (Real.log (n : ℝ) : ℂ) := by
    simp_rw [hi]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold signedSaddleEquation signedLimit
  rw [Complex.log_ofReal_mul hR (mul_ne_zero (by exact_mod_cast hε) hs), Finset.sum_sub_distrib, hsum]
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hr.ne'), Nat.cast_one]
  rw [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one] at hlogR
  linear_combination hlogR

theorem norm_signedSaddleEquation_sub_limit_le {ε : ℤ} (hε : ε ≠ 0) {r : ℕ} (hr : 0 < r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (z : ℝ) (j : ℤ)
    {n : ℕ} (hn : 0 < n) {M : ℝ} {s : ℂ} (hs : ‖s‖ ≤ M) (hs0 : s ≠ 0)
    (hAn : ∀ i, 4 ≤ A i * n) (hRM : ∀ i, largeScale r n * M ≤ (A i * n) / 4) :
    ‖signedSaddleEquation ε r A z j n s - signedLimit ε r A z j s‖ ≤
      (r : ℝ) * ‖Complex.digamma (gammaArgument ε ((largeScale r n : ℂ) * s)) -
        Complex.log ((largeScale r n : ℂ) * ((ε : ℂ) * s))‖ +
      ∑ i, (4 / (A i * n) + (3 / 2 : ℝ) * ((1 + largeScale r n * M) / (A i * n))) := by
  rw [signedSaddleEquation_sub_limit hε hr hA z j hn hs0]
  have hR : 0 ≤ largeScale r n := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).le
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Complex.norm_natCast]
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using
    Analytic.norm_digamma_affine_sub_log_le (hAn i) hR (hRM i) hs

theorem eventually_affine_conditions {r : ℕ} (hr : 0 < r) {A : ℝ} (hA : 0 < A) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, 4 ≤ A * n ∧ largeScale r n * M ≤ (A * n) / 4 := by
  have hratio : Tendsto (fun n : ℕ => (largeScale r n / (n : ℝ)) * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (largeScale_div_nat_tendsto hr).mul_const M
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
    (eventually_ge_atTop (4 / A)), hratio.eventually_lt_const
      (show (0 : ℝ) < A / 4 by positivity), eventually_gt_atTop (0 : ℕ)] with n hn hsmall hn0
  refine ⟨by simpa only [mul_comm] using (div_le_iff₀ hA).mp hn, ?_⟩
  rw [div_mul_eq_mul_div] at hsmall
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hn0)).mp hsmall).le.trans_eq (by ring)

theorem eventually_scaled_slit_in_signedKernelDomain {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {r : ℕ} (hr : 0 < r) {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℂ, s.re ≤ M → (ε : ℂ) * s ∈ Complex.slitPlane →
      (largeScale r n : ℂ) * s ∈ signedKernelDomain ε r A n := by
  have hcond := Filter.eventually_all.mpr (fun i => eventually_affine_conditions hr (hA i) M)
  filter_upwards [hcond, eventually_gt_atTop (0 : ℕ)] with n hn hn0 s hs hregion
  have hR : 0 < largeScale r n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn0) _
  refine ⟨gammaArgument_mem_slitPlane hε ?_, fun i => ?_⟩
  · have ht : (largeScale r n : ℂ) * ((ε : ℂ) * s) ∈ Complex.slitPlane := by
      apply (div_pos_real_mem_slitPlane_iff hR _).mp
      simpa only [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')] using hregion
    simpa only [mul_left_comm] using ht
  · have hle := mul_le_mul_of_nonneg_left hs hR.le
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.one_re, mul_zero, zero_mul, sub_zero]
    nlinarith [(hn i).1, (hn i).2]

theorem affineError_le_smallParameter {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {A : ℝ} (hA : 0 < A) (M : ℝ) :
    4 / (A * n) + (3 / 2 : ℝ) * ((1 + largeScale r n * M) / (A * n)) ≤
      ((11 + 3 * M) / (2 * A)) * smallParameter r n := by
  have he : 4 / (A * n) + (3 / 2 : ℝ) * ((1 + largeScale r n * M) / (A * n)) =
      (11 / (2 * A)) * (1 / (n : ℝ)) + (3 * M / (2 * A)) * (largeScale r n / n) := by
    field_simp
    ring
  rw [he, largeScale_div_nat r (by omega)]
  calc
    _ ≤ (11 / (2 * A)) * smallParameter r n +
        (3 * M / (2 * A)) * smallParameter r n :=
      add_le_add (mul_le_mul_of_nonneg_left (inv_nat_le_smallParameter hr hn)
        (show 0 ≤ 11 / (2 * A) by positivity)) le_rfl
    _ = _ := by ring


/-- Changing Gamma charts costs only the elementary digamma recurrence. -/
theorem norm_digamma_gammaArgument_sub_log_le {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {x : ℂ} (hx : (ε : ℂ) * x ∈ Complex.slitPlane) :
    ‖Complex.digamma (gammaArgument ε x) - Complex.log ((ε : ℂ) * x)‖ ≤
      ‖Complex.digamma ((ε : ℂ) * x) - Complex.log ((ε : ℂ) * x)‖ + ‖((ε : ℂ) * x)⁻¹‖ := by
  rcases hε with rfl | rfl
  · simp only [gammaArgument_one, Int.cast_one, one_mul]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · simp only [gammaArgument_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hx ⊢
    rw [show 1 - x = -x + 1 by ring,
      Complex.digamma_apply_add_one (-x) (Analytic.not_neg_nat_of_mem_slitPlane hx)]
    have he : Complex.digamma (-x) + (-x)⁻¹ - Complex.log (-x) =
        (Complex.digamma (-x) - Complex.log (-x)) + (-x)⁻¹ := by ring
    rw [he]
    exact norm_add_le _ _

theorem uniform_signed_digamma_region {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {r : ℕ} (hr : 3 ≤ r) {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℂ,
      κ ≤ ((ε : ℂ) * s).re ∨ η ≤ |((ε : ℂ) * s).im| →
      ‖Complex.digamma (gammaArgument ε ((largeScale r n : ℂ) * s)) -
        Complex.log ((largeScale r n : ℂ) * ((ε : ℂ) * s))‖ ≤
      (2 / κ + 1 + 9 / η + 4 * Real.pi + 1 / min κ η) * smallParameter r n := by
  filter_upwards [uniform_scaled_digamma_region_smallParameter hr hκ hη,
    eventually_ge_atTop (1 : ℕ)] with n hn hn1 s hs
  let t : ℂ := (ε : ℂ) * s
  change κ ≤ t.re ∨ η ≤ |t.im| at hs
  have ht : min κ η ≤ ‖t‖ := by
    rcases hs with hre | him
    · exact (min_le_left _ _).trans (hre.trans (Complex.re_le_norm t))
    · exact (min_le_right _ _).trans (him.trans (Complex.abs_im_le_norm t))
  have hm : 0 < min κ η := lt_min hκ hη
  have hR : 0 < largeScale r n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hslit : (largeScale r n : ℂ) * t ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    rcases hs with hre | him
    · left
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
        mul_pos hR (hκ.trans_le hre)
    · right
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using
        mul_ne_zero hR.ne' (abs_pos.mp (hη.trans_le him))
  have hinv : ‖((largeScale r n : ℂ) * t)⁻¹‖ ≤ (1 / min κ η) * smallParameter r n := by
    rw [norm_inv, norm_mul, Complex.norm_of_nonneg hR.le]
    calc
      _ ≤ (largeScale r n * min κ η)⁻¹ := inv_anti₀ (mul_pos hR hm)
        (mul_le_mul_of_nonneg_left ht hR.le)
      _ = (1 / min κ η) * (1 / largeScale r n) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_largeScale_le_smallParameter hr hn1) (by positivity)
  have hb := norm_digamma_gammaArgument_sub_log_le hε (x := (largeScale r n : ℂ) * s)
    (by simpa only [t, mul_left_comm] using hslit)
  have htBound := hn t hs
  calc
    _ ≤ ‖Complex.digamma ((largeScale r n : ℂ) * t) - Complex.log ((largeScale r n : ℂ) * t)‖ +
        ‖((largeScale r n : ℂ) * t)⁻¹‖ := by simpa only [t, mul_left_comm] using hb
    _ ≤ (2 / κ + 1 + 9 / η + 4 * Real.pi) * smallParameter r n +
        (1 / min κ η) * smallParameter r n := add_le_add htBound hinv
    _ = _ := by ring

theorem uniform_signedSaddleEquation_region {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (z : ℝ) (j : ℤ)
    {κ η M : ℝ} (hκ : 0 < κ) (hη : 0 < η) (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℂ, ‖s‖ ≤ M →
      κ ≤ ((ε : ℂ) * s).re ∨ η ≤ |((ε : ℂ) * s).im| →
      ‖signedSaddleEquation ε r A z j n s - signedLimit ε r A z j s‖ ≤ C * smallParameter r n := by
  let D := 2 / κ + 1 + 9 / η + 4 * Real.pi + 1 / min κ η
  let C := (r : ℝ) * D + ∑ i, ((11 + 3 * M) / (2 * A i))
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨C, ?_, ?_⟩
  · apply add_nonneg
    · exact mul_nonneg (Nat.cast_nonneg _) (by dsimp only [D]; positivity)
    · apply Finset.sum_nonneg
      intro i _
      have hi := hA i
      positivity
  · have hcond : ∀ᶠ n : ℕ in atTop, ∀ i,
        4 ≤ A i * n ∧ largeScale r n * M ≤ (A i * n) / 4 :=
      Filter.eventually_all.mpr (fun i => eventually_affine_conditions (by omega : 0 < r) (hA i) M)
    filter_upwards [uniform_signed_digamma_region hε hr hκ hη, hcond,
      eventually_ge_atTop (1 : ℕ)] with n hψ hc hn s hs hregion
    have hs0 : s ≠ 0 := by
      intro he
      simp only [he, mul_zero, Complex.zero_re, Complex.zero_im, abs_zero] at hregion
      rcases hregion with h | h <;> linarith
    have hb := norm_signedSaddleEquation_sub_limit_le hε0 (by omega : 0 < r) hA z j
      (by omega : 0 < n) hs hs0 (fun i => (hc i).1) (fun i => (hc i).2)
    have hu : (∑ i, (4 / (A i * n) + (3 / 2 : ℝ) * ((1 + largeScale r n * M) / (A i * n)))) ≤
        (∑ i, ((11 + 3 * M) / (2 * A i))) * smallParameter r n := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => affineError_le_smallParameter
        (show 1 ≤ r by omega) hn (hA i) M)
    exact hb.trans ((add_le_add (mul_le_mul_of_nonneg_left (hψ s hregion) (Nat.cast_nonneg _)) hu).trans_eq
      (by dsimp only [C, D]; ring))

end ThisWork
