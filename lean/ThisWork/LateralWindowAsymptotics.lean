module

public import ThisWork.LateralLocalData

/-! The actual regular Gamma model on its real saddle window has the shared
Neuschel expansion, with a common normalization for every polynomial moment. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric
open scoped Topology OnePoint

theorem continuousOn_scaled_lateral_power_left {r : ℕ} {A : Fin (r - 1) → ℝ}
    (hA : ∀ i, 0 < A i) (b : ℕ) (z : ℝ) (n k : ℕ) :
    ContinuousOn (fun u : ℝ => (u : ℂ) ^ k *
      signedKernel (-1) r b A z 0 n ((largeScale r n : ℂ) * (u : ℂ))) (Iio 0) := by
  intro u hu
  have hx : ((largeScale r n : ℂ) * (u : ℂ)).re < 1 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hR : 0 ≤ largeScale r n := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hu' : u < 0 := hu
    nlinarith
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.mul (by fun_prop)
  exact ContinuousAt.comp (f := fun t : ℝ => (largeScale r n : ℂ) * (t : ℂ))
    (differentiableAt_lateralKernel hA b z n hx).continuousAt (by fun_prop)

namespace LateralLocalData

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

theorem realWindowMoment_eq_phase (hr : 0 < r) (hA : ∀ i, 0 < A i) (b k : ℕ) :
    ∀ᶠ n : ℕ in atTop, D.realWindowMoment b k n =
      D.saddleKernel b n * D.localData.localMoment (largeScale r (D.localData.index n)) k n := by
  have hslit (s : ℂ) (hs : s ∈ ball (-(saddleScale r A z : ℂ)) D.radius) :
      (-1 : ℂ) * s ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using neg_pos.mpr (D.disk_left hs)))
  have hphase := (tendsto_add_atTop_nat D.localData.shift).eventually
    (D.family.eventually_signedKernel_eq_phase (Or.inr rfl : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1)
      hr hA (by simpa using hslit) b)
  filter_upwards [D.eventually_center_real, hphase] with n hcn hphase
  let F : ℂ → ℂ := fun s => signedKernel (-1) r b A z 0 (D.localData.index n) ((largeScale r (D.localData.index n) : ℂ) * s)
  have hm := D.localData.modelMoment_eq_phase (largeScale r (D.localData.index n)) k (n : OnePoint ℕ) F
    (by simpa only [Analytic.parameterShift_nat, F, CompactSaddleFamily.LocalParabolicData.index] using hphase)
  change D.localData.modelMoment F (D.localData.center n) k = D.saddleKernel b n *
    D.localData.localMoment (largeScale r (D.localData.index n)) k n at hm
  have hw := D.localData.modelMoment_eq_real_window (n : OnePoint ℕ)
    (σ := (D.localData.center n).re) (by
      change D.family.saddle (n + D.localData.shift) = ((D.localData.center n).re : ℂ) at hcn
      simpa only [Analytic.parameterShift_nat] using hcn)
    D.disk_left F k (continuousOn_scaled_lateral_power_left hA b z (D.localData.index n) k)
  change D.localData.modelMoment F ((D.localData.center n).re : ℂ) k = D.realWindowMoment b k n at hw
  rw [hcn] at hm
  rw [hw] at hm
  exact hm

end LateralLocalData
end ThisWork
