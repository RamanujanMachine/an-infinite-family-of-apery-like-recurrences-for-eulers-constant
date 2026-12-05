module

public import ThisWork.LocalModelMoments

/-! Exact identification of the parabolic local Laplace moments with the
actual Gamma-kernel contour windows. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric
open scoped Topology OnePoint

theorem quadraticArc_parabolicPoint (a auxB t : ℝ) :
    quadraticArc (2 * Complex.I * ((a : ℂ) + (auxB : ℂ) * Complex.I)) t =
      parabolicPoint a (auxB + t) - parabolicPoint a auxB := by
  unfold quadraticArc parabolicPoint
  push_cast
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

namespace CompactSaddleFamily.LocalParabolicData

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} {j : ℤ} {ζ : ℂ} {δ : ℝ}
    {S : CompactSaddleFamily r A z j ζ δ} {v : ℂ} (D : S.LocalParabolicData v)

noncomputable def localKernelMoment (b n : ℕ) (σ : ℂ) (k : ℕ) : ℂ :=
  D.modelMoment (fun s => kernel r b A z j n ((largeScale r n : ℂ) * s)) σ k

theorem eventually_localKernelMoment_eq_phase (hr : 0 < r) (hA : ∀ i, 0 < A i)
    (hslit : ball ζ δ ⊆ Complex.slitPlane) (b k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      D.localKernelMoment b (n + D.shift + S.firstIndex) (S.saddle (n + D.shift)) k =
        kernel r b A z j (n + D.shift + S.firstIndex)
          ((largeScale r (n + D.shift + S.firstIndex) : ℂ) * S.saddle (n + D.shift)) *
            D.localMoment (largeScale r (n + D.shift + S.firstIndex)) k n := by
  filter_upwards [(tendsto_add_atTop_nat D.shift).eventually
    (S.eventually_signedKernel_eq_phase (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1)
      hr hA (fun s hs => by simpa only [Int.cast_one, one_mul] using hslit hs) b)] with n hn
  rw [← kernel_eq_signedKernel] at hn
  change D.modelMoment (fun s => kernel r b A z j (n + D.shift + S.firstIndex)
      ((largeScale r (n + D.shift + S.firstIndex) : ℂ) * s)) (S.saddle (n + D.shift)) k = _
  simpa only [Analytic.parameterShift_nat] using
    D.modelMoment_eq_phase (largeScale r (n + D.shift + S.firstIndex)) k n
      (fun s => kernel r b A z j (n + D.shift + S.firstIndex)
        ((largeScale r (n + D.shift + S.firstIndex) : ℂ) * s))
      (fun t ht => by simpa only [Analytic.parameterShift_nat] using hn t ht)

end CompactSaddleFamily.LocalParabolicData
end ThisWork
