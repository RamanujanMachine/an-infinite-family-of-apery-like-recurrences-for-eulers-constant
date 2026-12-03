module

public import ThisWork.CanonicalBranches

/-! Distinct limiting saddle directions, including the negative-real direction. -/

@[expose] public section
namespace ThisWork

open Set

theorem branchAngle_mem_halfOpen {r : ℕ} (hr : 0 < r) (k : Fin r) :
    branchAngle r k ∈ Ico (-Real.pi) Real.pi := by
  by_cases hcut : 2 * (r / 2) = r ∧ k.val = 0
  · have hk : k = ⟨0, hr⟩ := Fin.ext hcut.2
    rw [hk, even_branchAngle_zero hr hcut.1.symm]
    exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
  · have h := branchAngle_mem_principal hr k (by omega)
    exact ⟨h.1.le, h.2⟩

theorem branchRho_injective {r : ℕ} (hr : 0 < r) :
    Function.Injective (fun k : Fin r => Phase.rho (branchAngle r k)) := by
  intro i j he
  have hi := branchAngle_mem_halfOpen hr i
  have hj := branchAngle_mem_halfOpen hr j
  have he' := congrArg (fun w : ℂ => w⁻¹) he
  simp only [Phase.rho, ← Complex.exp_neg] at he'
  have h := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by simpa using (show -Real.pi < -branchAngle r i by linarith [hi.2]))
    (by simpa using (show -branchAngle r i ≤ Real.pi by linarith [hi.1]))
    (by simpa using (show -Real.pi < -branchAngle r j by linarith [hj.2]))
    (by simpa using (show -branchAngle r j ≤ Real.pi by linarith [hj.1])) he'
  apply branchAngle_injective hr
  have him := congrArg Complex.im h
  simpa using him

end ThisWork
