module

public import ThisWork.CanonicalBranches

/-! Paper-facing definitions: `k : Fin r` denotes the paper's `j = k + 1`.
The zero Fourier label therefore belongs to the last branch, and even rank
includes the positive boundary label `r/2`. The fixed Hankel representative
is the one used throughout the contour-deformation development. -/

@[expose] public section
namespace ThisWork

/-- The paper's balanced Fourier label `ĵ`, for `j = k.val + 1`. -/
def paperLabel (r : ℕ) (k : Fin r) : ℤ :=
  if k.val + 1 ≤ r / 2 then (k.val + 1 : ℕ) else (k.val + 1 : ℕ) - (r : ℤ)

/-- Permute the analytic ordering into the paper's ordering. -/
def paperIndex (r : ℕ) (k : Fin r) : Fin r :=
  ⟨if k.val + 1 ≤ r / 2 then r / 2 - (k.val + 1) else r + r / 2 - (k.val + 1), by
    split_ifs <;> have := k.isLt <;> omega⟩

theorem branchLabel_paperIndex (r : ℕ) (k : Fin r) :
    branchLabel r (paperIndex r k) = paperLabel r k := by
  simp only [branchLabel, paperIndex, paperLabel]
  split_ifs <;> have := k.isLt <;> omega

theorem paperLabel_injective (r : ℕ) : Function.Injective (paperLabel r) := by
  intro i j hij
  dsimp only [paperLabel] at hij
  split_ifs at hij <;> have := i.isLt <;> have := j.isLt <;> apply Fin.ext <;> omega

noncomputable def paperIndexEquiv (r : ℕ) : Fin r ≃ Fin r :=
  Equiv.ofBijective (paperIndex r) (Finite.injective_iff_bijective.mp (by
    intro i j h
    apply paperLabel_injective r
    simpa only [branchLabel_paperIndex] using congrArg (branchLabel r) h))

theorem paperLabel_eq_zero_iff (r : ℕ) (k : Fin r) :
    paperLabel r k = 0 ↔ k.val + 1 = r := by
  dsimp only [paperLabel]
  split_ifs <;> have := k.isLt <;> omega

/-- The unlabelled kernel `K(a,b,n,x;z)`, with the positive-real logarithm of `z`. -/
noncomputable def paperKernel (r b : ℕ) (a : Fin (r - 1) → ℝ)
    (n : ℕ) (x : ℂ) (z : ℝ) : ℂ :=
  Complex.exp ((Real.log z : ℂ) * ((b : ℂ) * n - x)) *
    Complex.Gamma x ^ r * ∏ i, Complex.Gamma (((b : ℝ) - a i : ℂ) * n - x + 1)

/-- The labelled kernel `K_j = K exp(2πi ĵ x)`. -/
noncomputable def paperBranchKernel (r b : ℕ) (a : Fin (r - 1) → ℝ)
    (k : Fin r) (n : ℕ) (x : ℂ) (z : ℝ) : ℂ :=
  paperKernel r b a n x z * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * paperLabel r k * x)

theorem paperBranchKernel_eq_kernel (r b : ℕ) (a : Fin (r - 1) → ℝ)
    (k : Fin r) (n : ℕ) (x : ℂ) (z : ℝ) :
    paperBranchKernel r b a k n x z =
      kernel r b (fun i => (b : ℝ) - a i) z (paperLabel r k) n x := by
  unfold paperBranchKernel paperKernel kernel
  push_cast
  ring

/-- The paper's vector `I_j`: coordinate `q` is the moment `(bn-x)^q`. -/
noncomputable def paperIntegral (r b : ℕ) (a : Fin (r - 1) → ℝ)
    (z : ℝ) (k : Fin r) : ℕ → Fin r → ℂ :=
  branchIntegral r b (fun i => (b : ℝ) - a i) z (paperLabel r k)

theorem paperIntegral_apply (r b : ℕ) (a : Fin (r - 1) → ℝ)
    (z : ℝ) (k : Fin r) (n : ℕ) (q : Fin r) :
    paperIntegral r b a z k n q =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * hankelIntegral (1 / 2) 1
        (fun x => ((b : ℂ) * n - x) ^ q.val * paperBranchKernel r b a k n x z) := by
  simp only [paperBranchKernel_eq_kernel]
  rfl

/-- The limiting saddle direction `exp(-2πi ĵ/r)`. -/
noncomputable def paperRho (r : ℕ) (k : Fin r) : ℂ :=
  Phase.rho (-2 * Real.pi * (paperLabel r k : ℝ) / r)

theorem paperRho_eq_exp (r : ℕ) (k : Fin r) :
    paperRho r k = Complex.exp
      (-2 * (Real.pi : ℂ) * Complex.I * (paperLabel r k : ℂ) / (r : ℂ)) := by
  unfold paperRho Phase.rho
  congr 1
  push_cast
  ring

/-- The paper's final branch, `j = r`. -/
def paperRecessiveIndex (r : ℕ) (hr : 0 < r) : Fin r := ⟨r - 1, by omega⟩

@[simp] theorem paperLabel_recessiveIndex (r : ℕ) (hr : 0 < r) :
    paperLabel r (paperRecessiveIndex r hr) = 0 := by
  rw [paperLabel_eq_zero_iff]
  simp only [paperRecessiveIndex]
  omega

/-- Include the paper's indices `1,…,r-1` among `1,…,r`. -/
def paperDominantIndex (r : ℕ) (k : Fin (r - 1)) : Fin r :=
  ⟨k.val, lt_of_lt_of_le k.isLt (Nat.sub_le r 1)⟩

end ThisWork
