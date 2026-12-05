module

public import ThisWork.KernelApproximation
public import ThisWork.Regions
public import ThisWork.CompactFamilyTools

/-! A compact continuous family of actual arbitrary-rank saddles and its
limiting saddle. Existence is proved from the Gamma-kernel estimates. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric
open scoped Topology OnePoint

noncomputable def parameterEquation (ε : ℤ) (r : ℕ) (A : Fin (r - 1) → ℝ)
    (z : ℝ) (j : ℤ) (N : ℕ) : ℂ → OnePoint ℕ → ℂ :=
  Analytic.sequenceFamily (fun b => signedSaddleEquation ε r A z j (b + N)) (signedLimit ε r A z j)

structure CompactSaddleFamily (r : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ) (j : ℤ)
    (ζ : ℂ) (δ : ℝ)
    (equation : ℕ → ℂ → OnePoint ℕ → ℂ := parameterEquation 1 r A z j) where
  firstIndex : ℕ
  saddle : C(OnePoint ℕ, ℂ)
  errorConstant : ℝ
  saddle_limit : saddle ∞ = ζ
  saddle_mem : ∀ q, saddle q ∈ ball ζ (δ / 4)
  equation_zero : ∀ q, equation firstIndex (saddle q) q = 0
  equation_simple : ∀ q, deriv (fun s => equation firstIndex s q) (saddle q) ≠ 0
  displacement : ∀ b : ℕ, ‖saddle b - ζ‖ ≤ errorConstant * smallParameter r (b + firstIndex)
  continuous_equation : ContinuousOn (Function.uncurry (equation firstIndex))
    (ball ζ δ ×ˢ univ)
  holomorphic_equation : ∀ q, DifferentiableOn ℂ (fun s => equation firstIndex s q) (ball ζ δ)

/-- A quantitative holomorphic approximation constructs exact saddles and
compactifies their parameter family in one argument, for either Gamma chart. -/
theorem exists_compactSaddleFamily_of_approximation {r : ℕ} (hr : 0 < r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} {j : ℤ} {ζ : ℂ} {d : ℝ} (hd : 0 < d)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (F n) (ball ζ d))
    (hf : DifferentiableOn ℂ f (ball ζ d)) (hz : f ζ = 0) (hderiv : deriv f ζ ≠ 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ s ∈ closedBall ζ d, ‖F n s - f s‖ ≤ C * smallParameter r n) :
    Nonempty (CompactSaddleFamily r A z j ζ (d / 2)
      (fun N => Analytic.sequenceFamily (fun n => F (n + N)) f)) := by
  have hlim : TendstoUniformlyOn F f atTop (closedBall ζ d) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have ht := (smallParameter_tendsto hr).const_mul C
    simp only [mul_zero] at ht
    filter_upwards [hb, ht.eventually_lt_const hε] with n hn hsmall s hs
    rw [dist_eq_norm, norm_sub_rev]
    exact (hn s hs).trans_lt hsmall
  have hbound : ∀ᶠ n : ℕ in atTop, ‖F n ζ‖ ≤ C * smallParameter r n :=
    hb.mono (fun n hn => by simpa only [hz, sub_zero] using hn ζ (mem_closedBall_self hd.le))
  obtain ⟨_, _, _, K, _, hzeros⟩ := Analytic.exists_simple_zero_with_rate
    isOpen_ball (mem_ball_self hd) hF hf
      ((hlim.mono ball_subset_closedBall).tendstoLocallyUniformlyOn) hz hderiv hC hbound
  have hsmall : ∀ᶠ n : ℕ in atTop, K * smallParameter r n < d / 8 := by
    have ht := (smallParameter_tendsto hr).const_mul K
    exact ht.eventually_lt_const (by simpa only [mul_zero] using (show 0 < d / 8 by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hF.and (hzeros.and hsmall))
  have hselect : ∀ n : ℕ, ∃ s ∈ ball ζ (d / 8), F (n + N) s = 0 ∧
      deriv (F (n + N)) s ≠ 0 ∧ ‖s - ζ‖ ≤ K * smallParameter r (n + N) := by
    intro n
    obtain ⟨_, ⟨s, _, hs, hds, herr, _⟩, hnear⟩ := hN (n + N) (Nat.le_add_left N n)
    exact ⟨s, by simpa only [mem_ball, dist_eq_norm] using herr.trans_lt hnear, hs, hds, herr⟩
  choose σ hmem hzero hsimple herr using hselect
  have hσ : Tendsto σ atTop (𝓝 ζ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) herr
      (by simpa only [mul_zero, Function.comp_def] using
        ((smallParameter_tendsto hr).comp (tendsto_add_atTop_nat N)).const_mul K)
  have hsub : closedBall ζ (d / 2) ⊆ ball ζ d := closedBall_subset_ball (half_lt_self hd)
  have hhol (n : ℕ) := (hN (n + N) (Nat.le_add_left N n)).1
  have hcont := Analytic.continuousOn_sequenceFamily (isCompact_closedBall ζ (d / 2))
    (fun n => ((hhol n).mono hsub).continuousOn) ((hf.mono hsub).continuousOn)
    ((hlim.mono (fun _ hs => ball_subset_closedBall (hsub hs))).seq_tendstoUniformlyOn
      (fun n => n + N) (tendsto_add_atTop_nat N))
  refine ⟨{
    firstIndex := N
    saddle := OnePoint.continuousMapMkNat σ ζ hσ
    errorConstant := K
    saddle_limit := rfl
    saddle_mem := ?_
    equation_zero := ?_
    equation_simple := ?_
    displacement := herr
    continuous_equation := hcont.mono (Set.prod_mono ball_subset_closedBall Subset.rfl)
    holomorphic_equation := ?_ }⟩
  · intro q
    cases q with
    | infty => exact mem_ball_self (by positivity)
    | coe n =>
      change σ n ∈ ball ζ ((d / 2) / 4)
      simpa only [div_div, show (2 : ℝ) * 4 = 8 by norm_num] using hmem n
  · intro q
    cases q with
    | infty => exact hz
    | coe n => exact hzero n
  · intro q
    cases q with
    | infty => exact hderiv
    | coe n => exact hsimple n
  · intro q
    cases q with
    | infty => exact hf.mono (fun _ hs => hsub (ball_subset_closedBall hs))
    | coe n => exact (hhol n).mono (fun _ hs => hsub (ball_subset_closedBall hs))

/-- Both Gamma charts use the same saddle construction inside any chosen
open neighborhood. The Fourier label and the family's index label may differ. -/
theorem exists_compactSaddleFamily {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (z : ℝ) (j : ℤ) {label : ℤ}
    {ζ : ℂ} (hζ : (ε : ℂ) * ζ ∈ Complex.slitPlane) (hz : signedLimit ε r A z j ζ = 0)
    {U : Set ℂ} (hU : IsOpen U) (hζU : ζ ∈ U) :
    ∃ δ > 0, ball ζ δ ⊆ U ∧ Nonempty (CompactSaddleFamily r A z label ζ δ (parameterEquation ε r A z j)) := by
  obtain ⟨d, hd, κ, hκ, η, hη, M, hM, hsub, hregion⟩ := exists_local_slit_region hζ hU hζU
  have hslit (s : ℂ) (hs : s ∈ ball ζ d) : (ε : ℂ) * s ∈ Complex.slitPlane :=
    region_mem_slitPlane hκ hη (hregion s (ball_subset_closedBall hs)).2
  have hF : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (signedSaddleEquation ε r A z j n) (ball ζ d) := by
    filter_upwards [eventually_scaled_slit_in_signedKernelDomain hε (by omega : 0 < r) hA M] with n hn
    apply (differentiableOn_signedSaddleEquation hε r A z j n).mono
    intro s hs
    exact hn s ((Complex.re_le_norm s).trans (hregion s (ball_subset_closedBall hs)).1) (hslit s hs)
  have hf : DifferentiableOn ℂ (signedLimit ε r A z j) (ball ζ d) := fun s hs =>
    (hasDerivAt_signedLimit ε r A z j (hslit s hs)).differentiableAt.differentiableWithinAt
  have hderiv : deriv (signedLimit ε r A z j) ζ ≠ 0 := by
    rw [(hasDerivAt_signedLimit ε r A z j hζ).deriv]
    exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega : r ≠ 0))
      (mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero hζ)).2
  obtain ⟨C, hC, hb⟩ := uniform_signedSaddleEquation_region hε hr hA z j hκ hη hM
  refine ⟨d / 2, half_pos hd,
    (fun _ hs => hsub (ball_subset_closedBall (ball_subset_ball (by linarith : d / 2 ≤ d) hs))), ?_⟩
  apply exists_compactSaddleFamily_of_approximation (by omega : 0 < r) hd hF hf hz hderiv C hC
  filter_upwards [hb] with n hn s hs
  exact hn s (hregion s hs).1 (hregion s hs).2

namespace CompactSaddleFamily

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} {j : ℤ} {ζ : ℂ} {δ : ℝ}
    {equation : ℕ → ℂ → OnePoint ℕ → ℂ}
    (S : CompactSaddleFamily r A z j ζ δ equation)

include S in
theorem radius_pos : 0 < δ := by
  have h := pos_of_mem_ball (S.saddle_mem ∞)
  linarith

noncomputable def shiftedEquation (t : ℂ) (q : OnePoint ℕ) : ℂ :=
  equation S.firstIndex (t + S.saddle q) q

theorem shifted_mem {t : ℂ} (ht : t ∈ ball 0 (δ / 2)) (q : OnePoint ℕ) :
    t + S.saddle q ∈ ball ζ δ := by
  have hσ := S.saddle_mem q
  rw [mem_ball, dist_zero_right] at ht
  rw [mem_ball, dist_eq_norm] at hσ ⊢
  calc
    ‖t + S.saddle q - ζ‖ = ‖t + (S.saddle q - ζ)‖ := by rw [add_sub_assoc]
    _ ≤ ‖t‖ + ‖S.saddle q - ζ‖ := norm_add_le _ _
    _ < δ := by linarith [S.radius_pos]

theorem continuous_shiftedEquation :
    ContinuousOn (Function.uncurry S.shiftedEquation) (ball 0 (δ / 2) ×ˢ univ) := by
  have hshift : Continuous (fun w : ℂ × OnePoint ℕ => (w.1 + S.saddle w.2, w.2)) :=
    (continuous_fst.add (S.saddle.continuous.comp continuous_snd)).prodMk continuous_snd
  exact S.continuous_equation.comp hshift.continuousOn (fun w hw => ⟨S.shifted_mem hw.1 w.2, hw.2⟩)

theorem differentiableOn_shiftedEquation (q : OnePoint ℕ) :
    DifferentiableOn ℂ (fun t => S.shiftedEquation t q) (ball 0 (δ / 2)) :=
  (S.holomorphic_equation q).comp (differentiableOn_id.add_const (S.saddle q))
    (fun _ ht => S.shifted_mem ht q)

@[simp] theorem shiftedEquation_zero (q : OnePoint ℕ) : S.shiftedEquation 0 q = 0 := by
  simpa only [shiftedEquation, zero_add] using S.equation_zero q

theorem shiftedEquation_simple (q : OnePoint ℕ) : deriv (fun t => S.shiftedEquation t q) 0 ≠ 0 := by
  have he := deriv_comp_add_const (fun s => equation S.firstIndex s q) (S.saddle q) 0
  exact (by simpa only [shiftedEquation, zero_add] using he) ▸ S.equation_simple q

end CompactSaddleFamily

end ThisWork
