module

public import ThisWork.BoundaryNormalizedMoments
public import ThisWork.BranchGrowth

/-! Saddle data of the original even-rank Fourier branch, including its
normalized polynomial moments. -/

@[expose] public section
namespace ThisWork

open Set Filter Asymptotics
open scoped Topology

noncomputable def boundaryRemainder (r half : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ)
    (n : ℕ) : Fin r → ℂ :=
  ∑ i : Fin r, if i.val = 0 then 0 else
    ((-1 : ℂ) ^ i.val * ((r - 1).choose i.val : ℂ)) •
      branchIntegral r 0 A z ((half : ℤ) - i.val) n


theorem boundaryIntegral_fourier_split {r : ℕ} (hr : 0 < r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (half : ℕ) (hrh : r = 2 * half)
    (z : ℝ) (n : ℕ) :
    (2 * (Real.pi : ℂ) * Complex.I) ^ (r - 1) • boundaryIntegral r 0 A z n =
      branchIntegral r 0 A z half n + boundaryRemainder r half A z n := by
  classical
  rw [boundaryIntegral_fourier hr hA half hrh 0 z n]
  let zero : Fin r := ⟨0, hr⟩
  have h0 : ((-1 : ℂ) ^ zero.val * ((r - 1).choose zero.val : ℂ)) •
      branchIntegral r 0 A z ((half : ℤ) - zero.val) n = branchIntegral r 0 A z half n := by
    simp [zero]
  rw [← h0, boundaryRemainder]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ zero)]
  rw [add_comm]
  congr 1
  calc
    _ = ∑ i ∈ Finset.univ.erase zero, if i.val = 0 then (0 : Fin r → ℂ) else
        ((-1 : ℂ) ^ i.val * ((r - 1).choose i.val : ℂ)) •
          branchIntegral r 0 A z ((half : ℤ) - i.val) n := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi0 : i.val ≠ 0 := by
        intro he
        exact (Finset.mem_erase.mp hi).1 (Fin.ext he)
      simp only [hi0, ite_false]
    _ = _ := by
      apply Finset.sum_subset (Finset.erase_subset _ _)
      intro i _ hi
      have he : i = zero := by simpa using hi
      subst i
      simp only [zero, ite_true]


noncomputable def boundaryScalar (r : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ) (n : ℕ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * hankelIntegral (1 / 2) 1 (boundaryKernel r 0 A z n)

theorem boundaryIntegral_zero {r : ℕ} (hr : 0 < r)
    (A : Fin (r - 1) → ℝ) (z : ℝ) (n : ℕ) :
    boundaryIntegral r 0 A z n ⟨0, hr⟩ = boundaryScalar r A z n := by
  simp only [boundaryIntegral, pow_zero, one_mul]
  rfl

theorem boundaryScalar_hasLogNormGrowth {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (half : ℕ) (hrh : r = 2 * half) :
    HasLogNormGrowth r (commonScale r 0 A z) ((r : ℝ) * saddleScale r A z)
      (boundaryScalar r A z) := by
  obtain ⟨C, hC, hb⟩ := boundary_integral_growth hr hA hz half hrh 0
  have hcf : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ≠ 0 := inv_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_boundary_hankel_ne_zero hr hA hz half hrh 0] with n hn hn0
  exact ⟨norm_pos_iff.mpr (mul_ne_zero hcf hn0), hn⟩

theorem boundaryRemainder_isLittleO_scalar {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (half : ℕ) (hrh : r = 2 * half) :
    boundaryRemainder r half A z =o[atTop] boundaryScalar r A z := by
  have hhalf : r / 2 = half := by omega
  have hb := boundaryScalar_hasLogNormGrowth hr hA hz half hrh
  have hc : 0 < (r : ℝ) * saddleScale r A z :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (saddleScale_pos hA hz)
  have hterms (i : Fin r) :
      (fun n => if i.val = 0 then (0 : Fin r → ℂ) else
        ((-1 : ℂ) ^ i.val * ((r - 1).choose i.val : ℂ)) •
          branchIntegral r 0 A z ((half : ℤ) - i.val) n) =o[atTop] boundaryScalar r A z := by
    by_cases hi : i.val = 0
    · simpa only [hi, ite_true] using (isLittleO_zero (boundaryScalar r A z) atTop)
    · have hθ := branchAngle_mem_principal (by omega : 0 < r) i (Or.inr (by omega))
      have hj : (r : ℝ) * branchAngle r i = -2 * Real.pi * (((half : ℤ) - i.val : ℤ) : ℝ) := by
        simpa only [branchLabel, hhalf] using branchAngle_relation (by omega : 0 < r) i
      have hg := offCut_hasLogNormGrowth hr hA hz 0 ((half : ℤ) - i.val) hθ hj
      have hrate : -(r : ℝ) * saddleScale r A z * (Phase.rho (branchAngle r i)).re <
          (r : ℝ) * saddleScale r A z := by nlinarith [rho_re_gt_neg_one hθ]
      have ht := (hg.isLittleO (by omega : 1 < r) hb hrate).const_mul_left
        (fun _ : Fin r => (-1 : ℂ) ^ i.val * ((r - 1).choose i.val : ℂ))
      convert ht using 1
      funext n k
      simp only [hi, ite_false, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]

  have hs := Asymptotics.IsLittleO.sum (s := Finset.univ) (fun i _ => hterms i)
  convert hs using 1
  funext n
  simp only [Finset.sum_apply, boundaryRemainder]


/-- The original exceptional branch has the same normalized saddle moments
as the positive reflected auxiliary integral. -/
theorem evenBoundary_scalar_and_moments {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (half : ℕ) (hrh : r = 2 * half) :
    HasLogNormGrowth r (commonScale r 0 A z) ((r : ℝ) * saddleScale r A z)
      (fun n => (2 * (Real.pi : ℂ) * Complex.I) ^ (r - 1) * boundaryScalar r A z n) ∧
    ∀ k : Fin r, Tendsto (fun n =>
      ((2 * (Real.pi : ℂ) * Complex.I) ^ (r - 1) * boundaryScalar r A z n)⁻¹ *
        powerMomentTransform r n (branchIntegral r 0 A z half n) k)
      atTop (𝓝 ((-(saddleScale r A z : ℂ)) ^ k.val)) := by
  let C := (2 * (Real.pi : ℂ) * Complex.I) ^ (r - 1)
  have hC : C ≠ 0 := pow_ne_zero _
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hB := boundaryScalar_hasLogNormGrowth hr hA hz half hrh
  have hS : HasLogNormGrowth r (commonScale r 0 A z) ((r : ℝ) * saddleScale r A z)
      (fun n => C * boundaryScalar r A z n) := by
    simpa only [smul_eq_mul, add_zero] using
      hB.add_smaller hr (isLittleO_zero (boundaryScalar r A z) atTop) hC
  refine ⟨hS, ?_⟩
  have hR := (boundaryRemainder_isLittleO_scalar hr hA hz half hrh).norm_left.norm_right.tendsto_div_nhds_zero
  have hT (k : Fin r) : Tendsto (fun n =>
      powerMomentTransform r n (boundaryRemainder r half A z n) k / boundaryScalar r A z n)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hR
    filter_upwards [(largeScale_tendsto (by omega : 1 < r)).eventually (eventually_ge_atTop (1 : ℝ))]
      with n hn
    rw [norm_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    exact (norm_le_pi_norm _ k).trans (norm_powerMomentTransform_le hn _)
  intro k
  have haux : Tendsto (fun n => powerMomentTransform r n (boundaryIntegral r 0 A z n) k /
      boundaryScalar r A z n) atTop (𝓝 ((-(saddleScale r A z : ℂ)) ^ k.val)) := by
    simpa only [boundaryIntegral_zero] using boundary_normalized_powerMoment_tendsto hr hA hz half hrh k
  have hlim := haux.sub ((hT k).const_mul C⁻¹)
  simp only [mul_zero, sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [hB.choose_spec.2] with n hn
  have hBn : boundaryScalar r A z n ≠ 0 := norm_pos_iff.mp hn.1
  have he := congrArg (fun v : Fin r → ℂ => powerMomentTransform r n v k)
    (boundaryIntegral_fourier_split (by omega : 0 < r) hA half hrh z n)
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
  change _ = (C * boundaryScalar r A z n)⁻¹ * _
  field_simp
  linear_combination he

end ThisWork
