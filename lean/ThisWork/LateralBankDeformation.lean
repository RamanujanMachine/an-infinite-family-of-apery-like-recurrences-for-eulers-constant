module

public import ThisWork.LateralBankMass
public import ThisWork.RectangleDeformation

/-! Flatten the regular displaced bank by Cauchy's theorem, retaining its
finite vertical connector. The original meromorphic Hankel is not flattened. -/

@[expose] public section
namespace ThisWork

open Set Filter MeasureTheory
open scoped Topology

theorem lateral_scaled_moment_exp_tail {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (b k : ℕ) (z : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ M a : ℝ, ∀ u ≤ a,
      ‖((u : ℂ) / (largeScale r n : ℂ))^k * signedKernel (-1) r b A z 0 n u‖ ≤ M * Real.exp u := by
  obtain ⟨T, hT, hb⟩ := uniform_lateral_real_tail_decay hr hA b z ((k : ℝ) + 1)
  filter_upwards [hb, (largeScale_tendsto (by omega : 1 < r)).eventually (eventually_ge_atTop (1 : ℝ))]
    with n hn hR
  let R := largeScale r n
  let F := signedKernel (-1) r b A z 0 n
  let B := ‖F (-(R : ℂ) * (T : ℂ))‖
  refine ⟨T^k * B * Real.exp (R*T), -(R*T), fun u hu => ?_⟩
  have ht := Analytic.scaled_polynomial_tail_bound F hR hT k (le_refl B) (hn T le_rfl) u hu
  exact ht.trans_eq (by rw [Real.exp_add]; ring)

namespace LateralLocalData

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

noncomputable def modelConnector (b k n : ℕ) (v : ℝ) : ℂ :=
  ∫ t in v..0, Complex.I * D.bankIntegrand b k n t (1 / 2)

theorem bankMoment_deformation (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ v : ℝ, |v| ≤ D.bankHeight n →
      D.bankMoment b k n v - D.bankMoment b k n 0 + D.modelConnector b k n v = 0 := by
  filter_upwards [D.bankIntegrand_integrable hr hA hz b k,
    D.localData.index_tendsto.eventually (lateral_scaled_moment_exp_tail hr hA b 0 z),
    D.localData.index_tendsto.eventually (lateral_scaled_moment_exp_tail hr hA b k z),
    D.realWindow_geometry (by omega : 1 < r),
    ((mesoscopicHeight_scaled_ratio (by omega : 1 < r)).comp D.localData.index_tendsto).eventually_lt_const
      (show (0 : ℝ) < 1 by norm_num)] with n hni ht₀ ht hgeo hh
  intro v hv
  have hH : 0 ≤ D.bankHeight n := (abs_nonneg v).trans hv
  have hR := hgeo.1
  have hvR : |v| ≤ largeScale r (D.localData.index n) := hv.trans ((div_le_one hR).mp hh.le)
  obtain ⟨M₀, a₀, ht₀⟩ := ht₀
  obtain ⟨M, a, ht⟩ := ht
  simp only [pow_zero, one_mul] at ht₀
  let f : ℂ → ℂ := fun x => (x / (largeScale r (D.localData.index n) : ℂ))^k * signedKernel (-1) r b A z 0 (D.localData.index n) x
  have hf : DifferentiableOn ℂ f {x : ℂ | x.re < 1} := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    exact (by fun_prop : DifferentiableAt ℂ (fun x : ℂ => (x / (largeScale r (D.localData.index n) : ℂ))^k) x).mul
      (differentiableAt_lateralKernel hA b z (D.localData.index n) hx)
  apply Analytic.horizontal_tail_identity_of_exp_bound (f := f) hf (by norm_num)
    (hni v hv) (hni 0 (by simpa using hH))
  refine ⟨(2 : ℝ)^k * Real.exp (D.bankCost n) * (M₀ + M), min (-1) (min a₀ a), ?_⟩
  intro u hu t htmem
  have ht' : |t| ≤ |v| := by
    simpa only [zero_sub, abs_neg] using abs_sub_right_of_mem_uIcc htmem
  have hbound := norm_lateral_bank_power_le (by omega : 0 < r) hA b z (D.localData.index n) k hR
    (hu.trans (min_le_left _ _)) (ht'.trans (hv.trans (le_abs_self _))) (ht'.trans hvR)
  change ‖f ((u : ℂ) + (t : ℂ) * Complex.I)‖ ≤
    (2 : ℝ)^k * Real.exp (D.bankCost n) *
      (‖signedKernel (-1) r b A z 0 (D.localData.index n) u‖ +
        ‖((u : ℂ) / (largeScale r (D.localData.index n) : ℂ))^k * signedKernel (-1) r b A z 0 (D.localData.index n) u‖) at hbound
  have hu₀ : u ≤ a₀ := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hua : u ≤ a := hu.trans ((min_le_right _ _).trans (min_le_right _ _))
  apply hbound.trans
  calc
    _ ≤ (2 : ℝ)^k * Real.exp (D.bankCost n) * (M₀ * Real.exp u + M * Real.exp u) := by
      gcongr
      · exact ht₀ u hu₀
      · exact ht u hua
    _ = _ := by ring
end LateralLocalData
end ThisWork
