module

public import ThisWork.AsymmetricHankel
public import ThisWork.LateralMultiplier

/-! The original Hankel contour can be widened to the mesoscopic banks.
Both banks and the right connector are retained. No pole is crossed. -/

@[expose] public section
namespace ThisWork

open Filter
open scoped Topology

/-- Exact contour identity, before making any saddle or error estimates. -/
theorem branchIntegral_eq_mesoscopic {r : ℕ} (hr : 1 < r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i)
    (b : ℕ) (z : ℝ) (j : ℤ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : Fin r,
      branchIntegral r b A z j n k = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        asymmetricHankelIntegral (1 / 2) (-mesoscopicHeight r n) (mesoscopicHeight r n)
          (fun x => ((b : ℂ) * n - x) ^ k.val * kernel r b A z j n x) := by
  filter_upwards [(mesoscopicHeight_tendsto hr).eventually (eventually_ge_atTop (1 : ℝ))]
    with n hn k
  apply branchIntegral_eq_asymmetric (by omega) hA b z j n k (by norm_num)
  · intro i
    nlinarith [hA i, Nat.cast_nonneg (α := ℝ) n]
  · linarith
  · exact hn

theorem lateralVariable_neg (x : ℂ) : lateralVariable (-x) = (lateralVariable x)⁻¹ := by
  simp only [lateralVariable, mul_neg, neg_neg, Complex.exp_neg, inv_inv]

/-- The upper-bank multiplier is exponentially suppressed. This estimates
its contribution; it does not justify dropping that bank without an integral bound. -/
theorem mesoscopic_upper_multiplier_bound {r : ℕ} (hr : 1 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ,
      ‖((1 - lateralVariable ((u : ℂ) + (mesoscopicHeight r n : ℂ) * Complex.I))⁻¹) ^ r‖ ≤
        (2 * Real.exp (-2 * Real.pi * mesoscopicHeight r n)) ^ r := by
  have hb := (mesoscopic_periodic_error hr).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hb] with n hn u
  let x : ℂ := (u : ℂ) + (mesoscopicHeight r n : ℂ) * Complex.I
  have he : ‖lateralVariable (-x)‖ = Real.exp (-2 * Real.pi * mesoscopicHeight r n) := by
    rw [norm_lateralVariable]
    congr 1
    simp [x, Complex.mul_im]
  have hne : lateralVariable (-x) ≠ 0 := Complex.exp_ne_zero _
  have h := lateral_upper_multiplier_le r (q := lateralVariable (-x))
    (by rw [he]; exact hn.le) hne
  rw [lateralVariable_neg, inv_inv, ← lateralVariable_neg, he] at h
  exact h

end ThisWork
