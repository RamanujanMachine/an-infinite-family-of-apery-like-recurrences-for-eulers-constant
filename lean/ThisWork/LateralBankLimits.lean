module

public import ThisWork.LateralFiniteErrors
public import ThisWork.LateralBankPerturbation

/-! Saddle moments on the actual displaced banks, including their
periodic multipliers, obtained from the common Neuschel local expansion. -/

@[expose] public section
namespace ThisWork.LateralLocalData

open Set Filter MeasureTheory
open scoped Topology

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

theorem normalized_bankMoment_tendsto (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) (v : ℕ → ℝ) (hv : ∀ᶠ n : ℕ in atTop, |v n| ≤ D.bankHeight n) :
    Tendsto (fun n => D.realNormalizer b n * D.bankMoment b k n (v n)) atTop
      (𝓝 ((-(saddleScale r A z : ℂ)) ^ k)) := by
  have ht := ((D.real_normalized_moment_tendsto hr hA hz b k).sub
    (D.realFiniteSegment_vanish hr hA hz b k)).sub (D.modelConnector_vanish hr hA hz b k v hv)
  simp only [sub_zero] at ht
  obtain ⟨g, hg, C, hC, hb⟩ := D.real_moment_remainder hr hA hz b k
  apply ht.congr'
  filter_upwards [hb, D.bankMoment_deformation hr hA hz b k, hv] with n hn hbank hvn
  have hi := hn.1
  have hi' := hi.mono_set (show Iic (-1 : ℝ) ⊆ Iic (1 / 2 : ℝ) from fun u hu => hu.trans (by norm_num))
  have he := intervalIntegral.integral_Iic_sub_Iic hi' hi
  have hzero : D.bankMoment b k n 0 = ∫ u in Iic (-1 : ℝ),
      ((u : ℂ) / (largeScale r (D.localData.index n) : ℂ))^k * signedKernel (-1) r b A z 0 (D.localData.index n) u := by
    simp only [bankMoment, bankIntegrand, Complex.ofReal_zero, zero_mul, add_zero]
  rw [← hzero] at he
  change lateralRealMoment r b A z (D.localData.index n) k - D.bankMoment b k n 0 =
    ∫ u in (-1 : ℝ)..(1 / 2 : ℝ),
      ((u : ℂ) / (largeScale r (D.localData.index n) : ℂ))^k * signedKernel (-1) r b A z 0 (D.localData.index n) u at he
  linear_combination D.realNormalizer b n * he - D.realNormalizer b n * hbank (v n) hvn

theorem normalized_realBankMoment_tendsto (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) :
    Tendsto (fun n => D.realNormalizer b n * D.bankMoment b k n 0) atTop
      (𝓝 ((-(saddleScale r A z : ℂ)) ^ k)) := by
  exact D.normalized_bankMoment_tendsto hr hA hz b k (fun _ => 0)
    (Eventually.of_forall (fun n => by simpa only [abs_zero] using D.bankHeight_nonneg n))

theorem normalized_lower_periodicBankMoment_tendsto (hr : 3 ≤ r) (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b k : ℕ) :
    Tendsto (fun n => D.realNormalizer b n * D.periodicBankMoment b k n (-D.bankHeight n)) atTop
      (𝓝 ((-(saddleScale r A z : ℂ)) ^ k)) := by
  have hv : ∀ᶠ n : ℕ in atTop, |-D.bankHeight n| ≤ D.bankHeight n := by
    apply Eventually.of_forall
    intro n
    rw [abs_neg, abs_of_nonneg (D.bankHeight_nonneg n)]
  have ht := (D.normalized_bankMoment_tendsto hr hA hz b k (fun n => -D.bankHeight n) hv).add
    (D.lower_periodic_bank_error hr hA hz b k)
  simp only [add_zero] at ht
  convert ht using 1
  ext n
  ring

end ThisWork.LateralLocalData
