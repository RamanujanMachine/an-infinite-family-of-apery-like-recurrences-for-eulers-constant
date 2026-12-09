module

public import ThisWork.GammaLogDerivative
public import Mathlib.Analysis.Normed.Field.Lemmas

/-! Positive real trigamma from the differentiated Gauss approximation. -/

@[expose] public section
namespace ThisWork.Analytic

open Set Filter Finset
open scoped Topology

private theorem gaussDigamma_locallyUniform :
    TendstoLocallyUniformlyOn
      (fun n : ℕ => fun s : ℂ => Complex.log ((n + 1 : ℕ) : ℂ) -
        ∑ k ∈ range (n + 2), (s + (k : ℂ))⁻¹)
      Complex.digamma atTop {s : ℂ | 0 < s.re} := by
  let U : Set ℂ := {s | 0 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hg : DifferentiableOn ℂ Complex.Gamma U := fun s hs =>
    (Complex.differentiableAt_Gamma s (fun m => fun he => shifted_ne_zero_of_re_pos hs m (by simp [he]))).differentiableWithinAt
  have hseq : ∀ n : ℕ, DifferentiableOn ℂ (fun s => Complex.GammaSeq s (n + 1)) U :=
    fun n => differentiableOn_GammaSeq (Nat.succ_ne_zero n)
  have hc := (GammaSeq_tendsto_locally_uniform.deriv (Eventually.of_forall hseq) hU).div₀
    GammaSeq_tendsto_locally_uniform (hg.deriv hU).continuousOn hg.continuousOn
    (fun x hx => Complex.Gamma_ne_zero_of_re_pos hx)
  apply hc.congr
  intro n s hs
  exact logDeriv_GammaSeq (Nat.succ_ne_zero n) hs

theorem trigamma_gauss_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => ∑ k ∈ range (n + 2), ((a + (k : ℝ)) ^ 2)⁻¹)
      atTop (𝓝 (deriv Complex.digamma (a : ℂ)).re) := by
  let U : Set ℂ := {s | 0 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let F (n : ℕ) (s : ℂ) := Complex.log ((n + 1 : ℕ) : ℂ) -
    ∑ k ∈ range (n + 2), (s + (k : ℂ))⁻¹
  have hd (n : ℕ) (s : ℂ) (hs : s ∈ U) :
      HasDerivAt (F n) (∑ k ∈ range (n + 2), ((s + (k : ℂ)) ^ 2)⁻¹) s := by
    have hterm (k : ℕ) :
        HasDerivAt (fun t : ℂ => (t + (k : ℂ))⁻¹) (-((s + (k : ℂ)) ^ 2)⁻¹) s := by
      simpa [div_eq_mul_inv, Pi.inv_def] using ((hasDerivAt_id s).add_const (k : ℂ)).inv
        (shifted_ne_zero_of_re_pos hs k)
    simpa [F] using (hasDerivAt_const s (Complex.log ((n + 1 : ℕ) : ℂ))).fun_sub
      (HasDerivAt.fun_sum (fun k _ => hterm k))
  have hc := (gaussDigamma_locallyUniform.deriv
    (Eventually.of_forall (fun n s hs => (hd n s hs).differentiableAt.differentiableWithinAt)) hU)
  have h := hc.tendsto_at (show (a : ℂ) ∈ U by simpa [U] using ha)
  apply (Complex.continuous_re.tendsto _ |>.comp h).congr'
  refine Eventually.of_forall (fun n => ?_)
  change (deriv (F n) (a : ℂ)).re = _
  rw [(hd n (a : ℂ) (by simpa [U] using ha)).deriv]
  simp only [Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_pow,
    ← Complex.ofReal_inv, Complex.ofReal_re]

theorem trigamma_re_pos {a : ℝ} (ha : 0 < a) :
    0 < (deriv Complex.digamma (a : ℂ)).re := by
  have hb : 0 < (a ^ 2)⁻¹ := by positivity
  refine hb.trans_le (ge_of_tendsto (trigamma_gauss_limit ha) (Eventually.of_forall fun n => ?_))
  have hmem : 0 ∈ range (n + 2) := by simp
  simpa using (single_le_sum (f := fun k : ℕ => ((a + (k : ℝ)) ^ 2)⁻¹)
    (fun k _ => by positivity) hmem)

theorem trigamma_re_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (deriv Complex.digamma (b : ℂ)).re ≤ (deriv Complex.digamma (a : ℂ)).re := by
  apply le_of_tendsto_of_tendsto (trigamma_gauss_limit (ha.trans_le hab)) (trigamma_gauss_limit ha)
  apply Eventually.of_forall
  intro n
  apply sum_le_sum
  intro k _
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  exact inv_anti₀ (by positivity) (by nlinarith)

theorem inv_le_trigamma_re {a : ℝ} (ha : 0 < a) :
    a⁻¹ ≤ (deriv Complex.digamma (a : ℂ)).re := by
  have ht : Tendsto (fun n : ℕ => a⁻¹ - (a + ((n + 2 : ℕ) : ℝ))⁻¹)
      atTop (𝓝 a⁻¹) := by
    have h : Tendsto (fun n : ℕ => a + ((n + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp h)
  apply le_of_tendsto_of_tendsto ht (trigamma_gauss_limit ha)
  apply Eventually.of_forall
  intro n
  calc
    _ = ∑ k ∈ range (n + 2), ((a + (k : ℝ))⁻¹ - (a + ((k + 1 : ℕ) : ℝ))⁻¹) := by
      rw [sum_range_sub']
      simp
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      push_cast
      have hk : 0 < a + (k : ℝ) := by positivity
      have hk' : 0 < a + (k : ℝ) + 1 := by positivity
      field_simp
      nlinarith

end ThisWork.Analytic
