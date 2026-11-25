module

public import ThisWork.CanonicalIndependence
public import ThisWork.OffCutRecessiveness

/-! Strong recessiveness relative to every fixed combination supported on
the nonrecessive original branches. -/

@[expose] public section
namespace ThisWork

open Set Filter Asymptotics
open scoped Topology

theorem branch_combination_separationBound {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b : ℕ) (a : Fin r → ℂ) (ha : a ≠ 0)
    (hsupport : ∀ i, branchLabel r i = 0 → a i = 0) :
    HasSeparationBound r (separationRate r A z) (branchIntegral r b A z 0)
      (fun n => ∑ i, a i • branchIntegral r b A z (branchLabel r i) n) := by
  classical
  cases r with
  | zero => omega
  | succ s =>
    by_cases heven : 2 * ((s + 1) / 2) = s + 1
    · have hθ (i : Fin s) : branchAngle (s + 1) i.succ ∈ Ioo (-Real.pi) Real.pi :=
        branchAngle_mem_principal (by omega) i.succ (Or.inr (by simp))
      by_cases ha0 : a 0 = 0
      · have ha' : (fun i : Fin s => a i.succ) ≠ 0 := by
          intro hz
          apply ha
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact ha0
          · exact congrFun hz j
        have hs := offCut_separationBound hr (Nat.le_succ s) hA hz b
          (fun i : Fin s => branchLabel (s + 1) i.succ)
          (fun i : Fin s => branchAngle (s + 1) i.succ) hθ
          (fun i => branchAngle_relation (by omega) i.succ)
          ((branchAngle_injective (by omega : 0 < s + 1)).comp (Fin.succ_injective s))
          (fun i => a i.succ) ha' (fun i hi he => hi (hsupport i.succ he))
        have hsum (n : ℕ) :
            (∑ i : Fin (s + 1), a i • branchIntegral (s + 1) b A z (branchLabel (s + 1) i) n) =
              ∑ i : Fin s, a i.succ • branchIntegral (s + 1) b A z (branchLabel (s + 1) i.succ) n := by
          rw [Fin.sum_univ_succ]
          simp only [ha0, zero_smul, zero_add]
        simpa only [hsum] using hs
      · have hb : HasLogNormGrowth (s + 1) (commonScale (s + 1) b A z)
            ((s + 1 : ℕ) * saddleScale (s + 1) A z)
            (branchIntegral (s + 1) b A z (branchLabel (s + 1) 0)) := by
          simpa only [branchLabel, Fin.val_zero, Nat.cast_zero, sub_zero] using
            (evenBoundary_zeroCenter_hasLogNormGrowth hr hA hz ((s + 1) / 2) heven.symm).recenter_branch hr hA hz b
        have hc : 0 < (s + 1 : ℕ) * saddleScale (s + 1) A z :=
          mul_pos (Nat.cast_pos.mpr (by omega)) (saddleScale_pos hA hz)
        have hterms (i : Fin s) :
            (fun n => a i.succ • branchIntegral (s + 1) b A z (branchLabel (s + 1) i.succ) n) =o[atTop]
              branchIntegral (s + 1) b A z (branchLabel (s + 1) 0) := by
          have hrate : -(s + 1 : ℕ) * saddleScale (s + 1) A z *
              (Phase.rho (branchAngle (s + 1) i.succ)).re <
                (s + 1 : ℕ) * saddleScale (s + 1) A z := by nlinarith [rho_re_gt_neg_one (hθ i)]
          have h := ((branch_hasLogNormGrowth hr hA hz b i.succ).isLittleO (by omega) hb hrate).const_mul_left (fun _ : Fin (s + 1) => a i.succ)
          exact h
        have hsmall : (fun n => ∑ i : Fin s, a i.succ •
            branchIntegral (s + 1) b A z (branchLabel (s + 1) i.succ) n) =o[atTop]
              branchIntegral (s + 1) b A z (branchLabel (s + 1) 0) := by
          have h := Asymptotics.IsLittleO.sum (s := Finset.univ) (fun i _ => hterms i)
          convert h using 1
          funext n
          simp only [Finset.sum_apply]
        have hcomb : HasLogNormGrowth (s + 1) (commonScale (s + 1) b A z)
            ((s + 1 : ℕ) * saddleScale (s + 1) A z)
            (fun n => ∑ i, a i • branchIntegral (s + 1) b A z (branchLabel (s + 1) i) n) := by
          have h := hb.add_smaller hr hsmall ha0
          convert h using 1
          funext n
          rw [Fin.sum_univ_succ]
        have hbound := quantitative_separation_of_coefficient_bound
          (w := fun n => ∑ i, a i • branchIntegral (s + 1) b A z (branchLabel (s + 1) i) n) hr
          (recessive_hasLogNormGrowth hr hA hz b) hcomb
          (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) 0
          (Eventually.of_forall (fun _ => by simp))
        apply hbound.weaken
        dsimp only [separationRate]
        nlinarith [Real.neg_one_le_cos (2 * Real.pi / (s + 1 : ℕ))]

    · exact offCut_separationBound hr le_rfl hA hz b (branchLabel (s + 1)) (branchAngle (s + 1))
        (fun i => branchAngle_mem_principal (by omega) i (Or.inl (by omega)))
        (fun i => branchAngle_relation (by omega) i) (branchAngle_injective (by omega)) a ha
        (fun i hi he => hi (hsupport i he))

theorem branch_combination_stronglyRecessive {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z)
    (b : ℕ) (a : Fin r → ℂ) (ha : a ≠ 0)
    (hsupport : ∀ i, branchLabel r i = 0 → a i = 0) :
    (∀ᶠ n : ℕ in atTop, (∑ i, a i • branchIntegral r b A z (branchLabel r i) n) ≠ 0) ∧
      ∀ N : ℕ, Tendsto (fun n : ℕ => (n : ℝ) ^ N *
        (‖branchIntegral r b A z 0 n‖ /
          ‖∑ i, a i • branchIntegral r b A z (branchLabel r i) n‖)) atTop (𝓝 0) := by
  exact (branch_combination_separationBound hr hA hz b a ha hsupport).stronglyRecessive
    (by omega) (separationRate_pos hr hA hz)

end ThisWork
