module

public import ThisWork.PaperBranches
public import ThisWork.MellinBarnesAsymptotics

/-! Asymptotic extraction in the paper's indexing, including a quantitative
bound for every fixed nonzero combination of the first `r-1` branches. -/

@[expose] public section
namespace ThisWork

open Filter
open scoped Topology

theorem paperIntegral_linearIndependent {r : ℕ} (hr : 3 ≤ r)
    (b : ℕ) (a : Fin (r - 1) → ℝ) {z : ℝ}
    (hgap : ∀ i, 0 < (b : ℝ) - a i) (hz : 0 < z) :
    LinearIndependent ℂ (fun k : Fin r => paperIntegral r b a z k) := by
  have h := (branch_linearIndependent hr hgap hz b).comp
    (paperIndexEquiv r) (paperIndexEquiv r).injective
  simpa only [Function.comp_def, paperIndexEquiv, Equiv.ofBijective_apply,
    branchLabel_paperIndex, paperIntegral] using h

theorem paperCombination_separationBound {r : ℕ} (hr : 3 ≤ r)
    (b : ℕ) (a : Fin (r - 1) → ℝ) {z : ℝ}
    (hgap : ∀ i, 0 < (b : ℝ) - a i) (hz : 0 < z)
    (coeff : Fin r → ℂ) (hcoeff : coeff ≠ 0)
    (hsupport : ∀ k, paperLabel r k = 0 → coeff k = 0) :
    HasSeparationBound r (separationRate r (fun i => (b : ℝ) - a i) z)
      (paperIntegral r b a z (paperRecessiveIndex r (by omega)))
      (fun n => ∑ k, coeff k • paperIntegral r b a z k n) := by
  classical
  let e := paperIndexEquiv r
  let μ : Fin r → ℂ := fun k => coeff (e.symm k)
  have hlabel (k : Fin r) : branchLabel r (e k) = paperLabel r k :=
    branchLabel_paperIndex r k
  have hμ : μ ≠ 0 := by
    intro he
    apply hcoeff
    funext k
    simpa only [μ, Equiv.symm_apply_apply, Pi.zero_apply] using congrFun he (e k)
  have hs (k : Fin r) (hk : branchLabel r k = 0) : μ k = 0 := by
    apply hsupport
    rw [← hlabel, Equiv.apply_symm_apply, hk]
  have hsum (n : ℕ) : (∑ k, coeff k • paperIntegral r b a z k n) =
      ∑ k, μ k • branchIntegral r b (fun i => (b : ℝ) - a i) z (branchLabel r k) n := by
    apply Fintype.sum_equiv e
    intro k
    simp only [μ, Equiv.symm_apply_apply, paperIntegral, hlabel]
  simp_rw [hsum]
  simpa only [paperIntegral, paperLabel_recessiveIndex] using
    branch_combination_separationBound hr hgap hz b μ hμ hs

/-- A fixed combination of precisely the first `r-1` paper branches. -/
noncomputable def paperNonrecessiveCombination (r b : ℕ) (a : Fin (r - 1) → ℝ)
    (z : ℝ) (coeff : Fin (r - 1) → ℂ) (n : ℕ) : Fin r → ℂ :=
  ∑ k, coeff k • paperIntegral r b a z (paperDominantIndex r k) n

theorem paperNonrecessive_separationBound {r : ℕ} (hr : 3 ≤ r)
    (b : ℕ) (a : Fin (r - 1) → ℝ) {z : ℝ}
    (hgap : ∀ i, 0 < (b : ℝ) - a i) (hz : 0 < z)
    (coeff : Fin (r - 1) → ℂ) (hcoeff : coeff ≠ 0) :
    HasSeparationBound r (separationRate r (fun i => (b : ℝ) - a i) z)
      (paperIntegral r b a z (paperRecessiveIndex r (by omega)))
      (paperNonrecessiveCombination r b a z coeff) := by
  classical
  cases r with
  | zero => omega
  | succ s =>
    let full : Fin (s + 1) → ℂ := Fin.lastCases 0 coeff
    have hfull : full ≠ 0 := by
      intro he
      apply hcoeff
      funext k
      simpa only [full, Fin.lastCases_castSucc, Pi.zero_apply] using congrFun he k.castSucc
    have hs (k : Fin (s + 1)) (hk : paperLabel (s + 1) k = 0) : full k = 0 := by
      have he : k = Fin.last s := Fin.ext (by
        have h := (paperLabel_eq_zero_iff (s + 1) k).mp hk
        simp only [Fin.val_last]
        omega)
      simp only [he, full, Fin.lastCases_last]
    have hsum (n : ℕ) : (∑ k, full k • paperIntegral (s + 1) b a z k n) =
        paperNonrecessiveCombination (s + 1) b a z coeff n := by
      rw [Fin.sum_univ_castSucc]
      simp only [full, Fin.lastCases_castSucc, Fin.lastCases_last, zero_smul, add_zero]
      rfl
    simpa only [hsum] using paperCombination_separationBound hr b a hgap hz full hfull hs

/-- Asymptotic Extraction, with the paper's kernels, upper coordinates, and
branch ordering. Constants may depend on the fixed parameters and coefficients.
The theorem assumes only positive upper gaps; `TStar.asymptotic_extraction`
specializes it to the integer trajectory family in the paper. -/
theorem asymptotic_extraction {r : ℕ} (hr : 3 ≤ r)
    (b : ℕ) (a : Fin (r - 1) → ℝ) {z : ℝ}
    (hgap : ∀ i, 0 < (b : ℝ) - a i) (hz : 0 < z) :
    LinearIndependent ℂ (fun k : Fin r => paperIntegral r b a z k) ∧
    (∀ k : Fin r, ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop, ∃ E : ℝ,
      |E| ≤ C * (n : ℝ) ^ (1 - 2 / (r : ℝ)) ∧
      ‖paperIntegral r b a z k n‖ =
        commonScale r b (fun i => (b : ℝ) - a i) z n *
          Real.exp (-(r : ℝ) * saddleScale r (fun i => (b : ℝ) - a i) z *
            (paperRho r k).re * largeScale r n + E)) ∧
    0 < separationRate r (fun i => (b : ℝ) - a i) z ∧
    ∀ coeff : Fin (r - 1) → ℂ, coeff ≠ 0 →
      ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
        paperNonrecessiveCombination r b a z coeff n ≠ 0 ∧
        ‖paperIntegral r b a z (paperRecessiveIndex r (by omega)) n‖ /
            ‖paperNonrecessiveCombination r b a z coeff n‖ ≤
          Real.exp (-separationRate r (fun i => (b : ℝ) - a i) z * largeScale r n +
            C * (n : ℝ) ^ (1 - 2 / (r : ℝ))) := by
  refine ⟨paperIntegral_linearIndependent hr b a hgap hz, ?_,
    separationRate_pos hr hgap hz, ?_⟩
  · intro k
    simpa only [paperIntegral, branchLabel_paperIndex, branchAngle, paperRho] using
      branch_normEstimate hr hgap hz b (paperIndex r k)
  · intro coeff hcoeff
    obtain ⟨C, hC, hb⟩ := paperNonrecessive_separationBound hr b a hgap hz coeff hcoeff
    refine ⟨C, hC, ?_⟩
    filter_upwards [hb, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    simpa only [largeScale_mul_smallParameter r hn0] using hn

end ThisWork
