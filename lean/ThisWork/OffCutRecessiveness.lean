module

public import ThisWork.CenterNoncancellation
public import ThisWork.BranchGrowth
public import ThisWork.QuantitativeSeparation

/-! Strong recessiveness against every nontrivial off-cut combination. -/

@[expose] public section
namespace ThisWork

open Set Filter
open scoped Topology

theorem recessive_hasLogNormGrowth {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z) (b : ℕ) :
    HasLogNormGrowth r (commonScale r b A z) (-(r : ℝ) * saddleScale r A z)
      (branchIntegral r b A z 0) := by
  have hθ : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  simpa only [Phase.rho, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    Complex.one_re, mul_one] using offCut_hasLogNormGrowth hr hA hz b 0 hθ (by norm_num)

theorem offCut_separationBound {r d : ℕ} (hr : 3 ≤ r) (hd : d ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b : ℕ) (J : Fin d → ℤ) (θ : Fin d → ℝ) (hθ : ∀ i, θ i ∈ Ioo (-Real.pi) Real.pi)
    (hj : ∀ i, (r : ℝ) * θ i = -2 * Real.pi * J i)
    (hinj : Function.Injective θ) (a : Fin d → ℂ) (ha : a ≠ 0)
    (hsupport : ∀ i, a i ≠ 0 → J i ≠ 0) :
    HasSeparationBound r (separationRate r A z) (branchIntegral r b A z 0)
      (fun n => ∑ i, a i • branchIntegral r b A z (J i) n) := by
  classical
  obtain ⟨j, haj⟩ := Function.ne_iff.mp ha
  have hj0 := hsupport j haj
  have hrec := recessive_hasLogNormGrowth hr hA hz b
  have hdom := offCut_hasLogNormGrowth hr hA hz b (J j) (hθ j) (hj j)
  have hc : 0 < (r : ℝ) * saddleScale r A z :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (saddleScale_pos hA hz)
  have hrate : separationRate r A z ≤
      -(r : ℝ) * saddleScale r A z * (Phase.rho (θ j)).re -
        (-(r : ℝ) * saddleScale r A z) := by
    dsimp only [separationRate]
    nlinarith [mul_le_mul_of_nonneg_left (offCut_rho_re_le_cos hr (hθ j) (hj j) hj0) hc.le]
  obtain ⟨K, hK, hb⟩ := offCut_noncancellation hr hd hA hz b J θ hθ hj hinj
  exact (quantitative_separation_of_coefficient_bound hr hrec hdom
    (norm_pos_iff.mpr haj) hK (3 * (r - 1))
    (hb.mono (fun _ hn => hn a j))).weaken hrate


end ThisWork
