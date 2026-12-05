module

public import ThisWork.LateralFiniteErrors

/-! Finite edges of the original meromorphic Hankel contour. The banks
stay above or below all poles and the right connector has positive real part. -/

@[expose] public section
namespace ThisWork.LateralLocalData

open Set Filter MeasureTheory
open scoped Topology

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

noncomputable def originalBankSegment (b k : ℕ) (j : ℤ) (n : ℕ) (v : ℝ) : ℂ :=
  ∫ u in (-1 : ℝ)..(1 / 2 : ℝ),
    ((((u : ℂ) + (v : ℂ) * Complex.I) / (largeScale r (D.localData.index n) : ℂ))^k *
      kernel r b A z j (D.localData.index n) ((u : ℂ) + (v : ℂ) * Complex.I))

noncomputable def originalConnector (b k : ℕ) (j : ℤ) (n : ℕ) : ℂ :=
  ∫ v in (-D.bankHeight n)..D.bankHeight n,
    Complex.I * (((((1 / 2 : ℝ) : ℂ) + (v : ℂ) * Complex.I) / (largeScale r (D.localData.index n) : ℂ))^k *
      kernel r b A z j (D.localData.index n) (((1 / 2 : ℝ) : ℂ) + (v : ℂ) * Complex.I))

theorem originalFiniteIntegral_vanish (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) (j : ℤ) {L : ℝ} (hL : 0 ≤ L) (a d : ℕ → ℝ) (x w : ℕ → ℝ → ℂ)
    (hb : ∀ᶠ n : ℕ in atTop,
      (∀ t ∈ uIoc (a n) (d n),
        (x n t).re ∈ Icc (-1 : ℝ) (1 / 2) ∧
        (1 ≤ |(x n t).im| ∨ (x n t).re = 1 / 2) ∧
        |(x n t).im| ≤ D.bankHeight n ∧ ‖w n t‖ ≤ 1) ∧
      |d n - a n| ≤ L * (1 + largeScale r (D.localData.index n))) :
    Tendsto (fun n => D.realNormalizer b n * ∫ t in a n..d n,
      w n t * ((x n t / (largeScale r (D.localData.index n) : ℂ))^k * kernel r b A z j (D.localData.index n) (x n t)))
      atTop (𝓝 0) := by
  obtain ⟨B, hB, C, hC, E, hE, hkernel⟩ := uniform_scaled_kernel_finiteHankel_bound hr hA hz b k j
  apply D.finite_integral_vanish hr hA hz b C E (L := L) hB hL a d
  filter_upwards [hb, D.localData.index_tendsto.eventually hkernel] with n hn hkn
  refine ⟨fun t ht => ?_, hn.2⟩
  obtain ⟨hre, hsafe, him, hw⟩ := hn.1 t ht
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hcost : 0 ≤ D.bankCost n := by
    dsimp only [bankCost]
    exact mul_nonneg (by linarith) (by positivity)
  rw [norm_mul]
  calc
    _ ≤ ‖(x n t / (largeScale r (D.localData.index n) : ℂ))^k * kernel r b A z j (D.localData.index n) (x n t)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hw
    _ ≤ B * commonScale r b A z (D.localData.index n) *
        Real.exp (C * (1 + Real.log (D.localData.index n : ℝ)) + E * |(x n t).im|) := hkn _ hre hsafe
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hB (commonScale_pos hA hz b _).le)
      dsimp only [finiteCost]
      nlinarith [mul_le_mul_of_nonneg_left him hE]

theorem originalBankSegment_vanish (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) (j : ℤ) (v : ℕ → ℝ)
    (hv : ∀ᶠ n : ℕ in atTop, 1 ≤ |v n| ∧ |v n| ≤ D.bankHeight n) :
    Tendsto (fun n => D.realNormalizer b n * D.originalBankSegment b k j n (v n)) atTop (𝓝 0) := by
  suffices h : Tendsto (fun n => D.realNormalizer b n * ∫ u in (-1 : ℝ)..(1 / 2 : ℝ),
      (1 : ℂ) * ((((u : ℂ) + (v n : ℂ) * Complex.I) / (largeScale r (D.localData.index n) : ℂ))^k *
        kernel r b A z j (D.localData.index n) ((u : ℂ) + (v n : ℂ) * Complex.I))) atTop (𝓝 0) by
    simpa only [one_mul, originalBankSegment] using h
  apply D.originalFiniteIntegral_vanish hr hA hz b k j (L := 2) (by norm_num)
    (fun _ => -1) (fun _ => 1 / 2) (fun n u => (u : ℂ) + (v n : ℂ) * Complex.I) (fun _ _ => 1)
  filter_upwards [hv] with n hn
  constructor
  · intro t ht
    have ht' : t ∈ Icc (-1 : ℝ) (1 / 2) := by
      have ht' := uIoc_subset_uIcc ht
      rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1 / 2)] at ht'
    simpa using And.intro ht' (And.intro (Or.inl hn.1) (And.intro hn.2 (show ‖(1 : ℂ)‖ ≤ 1 by simp)))
  · have hR : 0 ≤ largeScale r (D.localData.index n) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    norm_num only
    nlinarith

theorem originalConnector_vanish (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) (j : ℤ) :
    Tendsto (fun n => D.realNormalizer b n * D.originalConnector b k j n) atTop (𝓝 0) := by
  apply D.originalFiniteIntegral_vanish hr hA hz b k j (L := 2) (by norm_num)
    (fun n => -D.bankHeight n) D.bankHeight
    (fun _ v => (((1 / 2 : ℝ) : ℂ) + (v : ℂ) * Complex.I)) (fun _ _ => Complex.I)
  filter_upwards [D.realWindow_geometry (by omega : 1 < r),
    ((mesoscopicHeight_scaled_ratio (by omega : 1 < r)).comp D.localData.index_tendsto).eventually_lt_const
      (show (0 : ℝ) < 1 by norm_num)] with n hgeo hh
  have hR := hgeo.1
  have hhR : D.bankHeight n ≤ largeScale r (D.localData.index n) := (div_le_one hR).mp hh.le
  have hh0 := D.bankHeight_nonneg n
  constructor
  · intro t ht
    have ht' : t ∈ Icc (-D.bankHeight n) (D.bankHeight n) := by
      have ht' := uIoc_subset_uIcc ht
      rwa [uIcc_of_le (by linarith : -D.bankHeight n ≤ D.bankHeight n)] at ht'
    have htH : |t| ≤ D.bankHeight n := abs_le.mpr ht'
    norm_num only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, mul_one, sub_zero, zero_add, add_zero, Complex.norm_I, le_refl]
    exact ⟨⟨by norm_num, le_rfl⟩, Or.inr trivial, htH, trivial⟩
  · rw [sub_neg_eq_add, abs_of_nonneg (by positivity : 0 ≤ D.bankHeight n + D.bankHeight n)]
    linarith

end ThisWork.LateralLocalData
