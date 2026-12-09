module

public import ThisWork.PowerMomentNorms
public import ThisWork.PascalTranslation
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The explicit lower triangular change from Euler moments to scaled
power moments, with polynomial conditioning in both directions. -/

@[expose] public section
namespace ThisWork

open Filter
open scoped Topology

private theorem translateMoments_powers (r : ℕ) (w x : ℂ) :
    translateMoments r w (fun k => x ^ k.val) = fun k => (w + x) ^ k.val := by
  funext k
  rw [translateMoments, Fin.sum_univ_eq_sum_range
    (fun i => w ^ (k.val-i) * (k.val.choose i : ℂ) * x ^ i), add_comm w x, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem translateMoments_cancel (r : ℕ) (hr : 0 < r) (w : ℂ) (v : Fin r → ℂ) :
    translateMoments r (-w) (translateMoments r w v) = v := by
  let x (i : Fin r) : ℂ := (i.val : ℂ)
  have hx : Function.Injective x := fun i j h => Fin.ext (Nat.cast_injective h)
  have hb : LinearIndependent ℂ (fun i : Fin r => fun k : Fin r => x i ^ k.val) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hb
    (Module.finrank_fintype_fun_eq_card (R := ℂ) (η := Fin r)).symm
  have he : (translateMomentsLinear r (-w)).comp (translateMomentsLinear r w) = LinearMap.id := by
    apply B.ext
    intro i
    change translateMoments r (-w) (translateMoments r w (B i)) = B i
    have hBi : B i = fun k : Fin r => x i ^ k.val :=
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
    rw [hBi, translateMoments_powers, translateMoments_powers, neg_add_cancel_left]
  exact congrArg (fun f : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) => f v) he

noncomputable def momentTranslationEquiv (r : ℕ) (hr : 0 < r) (w : ℂ) :
    (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ) :=
  { translateMomentsLinear r w with
    invFun := translateMoments r (-w)
    left_inv := translateMoments_cancel r hr w
    right_inv := fun v => by simpa only [translateMomentsLinear, neg_neg] using translateMoments_cancel r hr (-w) v }

noncomputable def powerMomentEquiv (r n : ℕ) (hn : 0 < n) :
    (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ) :=
  { powerMomentTransform r n with
    invFun := fun v k => (-(largeScale r n : ℂ)) ^ k.val * v k
    left_inv := by
      intro v
      funext k
      have h : (-(largeScale r n : ℂ)) ^ k.val ≠ 0 := pow_ne_zero _
        (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'))
      change _ * (_⁻¹ * _) = _
      rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]
    right_inv := by
      intro v
      funext k
      have h : (-(largeScale r n : ℂ)) ^ k.val ≠ 0 := pow_ne_zero _
        (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'))
      change _⁻¹ * (_ * _) = _
      rw [← mul_assoc, inv_mul_cancel₀ h, one_mul] }

/-- Lemma 14's transform. At the unused index zero take the identity. -/
noncomputable def paperMomentTransform (r b : ℕ) (hr : 0 < r) (n : ℕ) :
    (Fin r → ℂ) ≃L[ℂ] (Fin r → ℂ) :=
  if hn : 0 < n then
    ((momentTranslationEquiv r hr (-(b : ℂ) * n)).trans (powerMomentEquiv r n hn)).toContinuousLinearEquiv
  else ContinuousLinearEquiv.refl ℂ _

theorem paperMomentTransform_apply {r b n : ℕ} (hr : 0 < r) (hn : 0 < n) (v : Fin r → ℂ) :
    paperMomentTransform r b hr n v =
      powerMomentTransform r n (translateMoments r (-(b : ℂ)*n) v) := by
  rw [paperMomentTransform, dite_eq_left hn]
  rfl

/-- Explicit rows of the lower triangular matrix (T_n). -/
theorem paperMomentTransform_entry {r b n : ℕ} (hr : 0 < r) (hn : 0 < n) (v : Fin r → ℂ)
    (k : Fin r) :
    paperMomentTransform r b hr n v k =
      ∑ i : Fin (k.val + 1),
        ((k.val.choose i.val : ℂ) * (-(b : ℂ)*n)^(k.val-i.val) /
          (-(largeScale r n : ℂ))^k.val) * v ⟨i.val, by omega⟩ := by
  rw [paperMomentTransform_apply hr hn]
  change ((-(largeScale r n : ℂ)) ^ k.val)⁻¹ * translateMoments r (-(b : ℂ) * n) v k = _
  rw [translateMoments, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_eq_mul_inv]
  ring

theorem paperMomentTransform_symm_apply {r b n : ℕ} (hr : 0 < r) (hn : 0 < n) (v : Fin r → ℂ) :
    (paperMomentTransform r b hr n).symm v =
      translateMoments r ((b : ℂ)*n) (fun k => (-(largeScale r n : ℂ))^k.val * v k) := by
  rw [paperMomentTransform, dite_eq_left hn]
  have h : -(-(b : ℂ) * n) = (b : ℂ)*n := by ring
  change translateMoments r (-(-(b : ℂ) * n))
    (fun k => (-(largeScale r n : ℂ))^k.val * v k) = _
  rw [h]

theorem paperMomentTransform_norm_bounds {r b n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    ‖(paperMomentTransform r b hr n : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ))‖ ≤
      (1 + (b : ℝ)) ^ (r - 1) * (n : ℝ) ^ (2 * (r - 1)) ∧
    ‖((paperMomentTransform r b hr n).symm : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ))‖ ≤
      (1 + (b : ℝ)) ^ (r - 1) * (n : ℝ) ^ (2 * (r - 1)) := by
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hR : 1 ≤ largeScale r n := by
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    exact Real.one_le_rpow hn1 (sub_nonneg.mpr (div_le_self zero_le_one hr'))
  have hRn : largeScale r n ≤ (n : ℝ) :=
    Real.rpow_le_self_of_one_le hn1 (by linarith [div_nonneg zero_le_one (Nat.cast_nonneg (α := ℝ) r)])
  have hpoly : (1 + (b : ℝ) * n) ^ (r - 1) ≤
      (1 + (b : ℝ)) ^ (r - 1) * (n : ℝ) ^ (r - 1) := by
    rw [← mul_pow]
    gcongr
    nlinarith
  have hpow : 1 ≤ (n : ℝ) ^ (r - 1) := one_le_pow₀ hn1
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖paperMomentTransform r b hr n v‖ ≤ _
    rw [paperMomentTransform_apply hr hn]
    apply (norm_powerMomentTransform_le hR _).trans
    have h := norm_translateMoments_le r (-(b : ℂ) * n) v
    simp only [norm_mul, norm_neg, Complex.norm_natCast] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [two_mul, pow_add, ← mul_assoc]
    exact hpoly.trans (le_mul_of_one_le_right (by positivity) hpow)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖(paperMomentTransform r b hr n).symm v‖ ≤ _
    rw [paperMomentTransform_symm_apply hr hn]
    have h := norm_translateMoments_le r ((b : ℂ) * n)
      (fun k => (-(largeScale r n : ℂ)) ^ k.val * v k)
    simp only [norm_mul, Complex.norm_natCast] at h
    have hinv : ‖fun k : Fin r => (-(largeScale r n : ℂ)) ^ k.val * v k‖ ≤
        (n : ℝ) ^ (r - 1) * ‖v‖ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro k
      rw [norm_mul, norm_pow, norm_neg, Complex.norm_of_nonneg (zero_le_one.trans hR)]
      apply mul_le_mul _ (norm_le_pi_norm v k) (norm_nonneg _) (by positivity)
      exact (pow_le_pow_right₀ hR (by omega : k.val ≤ r - 1)).trans
        (pow_le_pow_left₀ (zero_le_one.trans hR) hRn _)
    apply h.trans
    refine (mul_le_mul hpoly hinv (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [two_mul, pow_add]
    ring

end ThisWork
