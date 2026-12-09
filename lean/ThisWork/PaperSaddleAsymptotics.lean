module

public import ThisWork.PaperMomentTransform
public import ThisWork.SaddleAsymptotics
public import ThisWork.PaperBranches
public import ThisWork.CenterNormComparison

/-! Paper-facing form of the saddle asymptotics lemma. -/

@[expose] public section
namespace ThisWork

open Filter
open scoped Topology

namespace SaddleAsymptotics

theorem recentered_zeroth_growth {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ}
    {j : ℤ} {ζ : ℂ} (D : SaddleAsymptotics r A z j ζ) (hr : 3 ≤ r)
    (hA : ∀ i, 0 < A i) (hz : 0 < z) (b : ℕ) :
    HasLogNormGrowth r (commonScale r b A z) (-(r : ℝ) * ζ.re)
      (fun n => branchIntegral r b A z j n ⟨0, by omega⟩) := by
  obtain ⟨C, hC, hb⟩ := D.zeroth_growth hr
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with n hn
  have he := congrArg (fun v : Fin r → ℂ => v ⟨0, by omega⟩)
    (branchIntegral_change_center (by omega) hA b 0 z j n)
  have he' : branchIntegral r b A z j n ⟨0, by omega⟩ =
      Complex.exp ((Real.log z : ℂ) * ((b : ℂ) * n)) * branchIntegral r 0 A z j n ⟨0, by omega⟩ := by
    simpa [translateMoments] using he
  rw [he', norm_mul, Complex.norm_exp]
  refine ⟨mul_pos (Real.exp_pos _) hn.1, ?_⟩
  have hreal : (((Real.log z : ℂ) * ((b : ℂ) * n))).re = Real.log z * ((b : ℝ) * n) := by simp
  rw [Real.log_mul (Real.exp_ne_zero _) hn.1.ne', Real.log_exp, hreal,
    log_commonScale_center hA hz b n]
  convert hn.2 using 1
  congr 1
  ring

end SaddleAsymptotics

/-- Lemma 14 in paper order. The explicit common change of moments has
polynomial bounds in both directions, and the scalar normalization is
the actual zeroth integral component. -/
theorem paper_saddle_asymptotics {r : ℕ} (hr : 3 ≤ r) (b : ℕ) (a : Fin (r - 1) → ℝ)
    {z : ℝ} (hz : 0 < z) (hgap : ∀ i, 0 < (b : ℝ) - a i) :
    (∃ C ≥ 0, ∃ D : ℕ, ∀ n : ℕ, 0 < n →
      ‖(paperMomentTransform r b (by omega) n : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ))‖ ≤ C * (n : ℝ)^D ∧
      ‖((paperMomentTransform r b (by omega) n).symm : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ))‖ ≤
        C * (n : ℝ)^D) ∧
    ∀ j : Fin r,
      (∀ᶠ n : ℕ in atTop, paperIntegral r b a z j n ⟨0, by omega⟩ ≠ 0) ∧
      Tendsto (fun n k => paperMomentTransform r b (by omega) n (paperIntegral r b a z j n) k /
        paperIntegral r b a z j n ⟨0, by omega⟩) atTop
        (𝓝 (fun k => ((saddleScale r (fun i => (b : ℝ) - a i) z : ℂ) * paperRho r j)^k.val)) ∧
      HasLogNormGrowth r (commonScale r b (fun i => (b : ℝ) - a i) z)
        (-(r : ℝ) * ((saddleScale r (fun i => (b : ℝ) - a i) z : ℂ) * paperRho r j).re)
        (fun n => paperIntegral r b a z j n ⟨0, by omega⟩) := by
  refine ⟨⟨(1 + (b : ℝ))^(r-1), by positivity, 2*(r-1), fun n hn =>
    paperMomentTransform_norm_bounds (by omega) hn⟩, ?_⟩
  intro j
  obtain ⟨D⟩ := branch_saddle_asymptotics hr hgap hz (paperIndex r j)
  have hlabel := branchLabel_paperIndex r j
  have hangle : Phase.rho (branchAngle r (paperIndex r j)) = paperRho r j := by
    rw [paperRho, branchAngle, hlabel]
  have hg := D.recentered_zeroth_growth hr hgap hz b
  rw [hlabel, hangle] at hg
  have hg' := hg
  obtain ⟨_, _, hb⟩ := hg'
  refine ⟨hb.mono (fun n hn => norm_pos_iff.mp hn.1), ?_, hg⟩
  apply tendsto_pi_nhds.mpr
  intro k
  have h := D.normalized_recentered_moments (by omega) hgap b k
  rw [hlabel, hangle] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [paperMomentTransform_apply (by omega) hn]
  rfl

end ThisWork
