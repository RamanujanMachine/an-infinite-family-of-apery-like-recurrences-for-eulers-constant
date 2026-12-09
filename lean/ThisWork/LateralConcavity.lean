module

public import ThisWork.LateralLocalData
public import ThisWork.TrigammaBounds
public import ThisWork.LogNorm
public import Mathlib.Analysis.Convex.Deriv

/-! The real reflected kernel is strictly log-concave up to its first right pole. -/

@[expose] public section
namespace ThisWork

open Set Filter
open scoped Topology OnePoint

private theorem hasDerivAt_re_digamma {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun u : ℝ => (Complex.digamma (u : ℂ)).re)
      (deriv Complex.digamma (a : ℂ)).re a := by
  let U : Set ℂ := {s | 0 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hg : DifferentiableOn ℂ Complex.Gamma U := fun s hs =>
    (Complex.differentiableAt_Gamma s (fun k he =>
      Analytic.shifted_ne_zero_of_re_pos hs k (by simp [he]))).differentiableWithinAt
  have hd : DifferentiableOn ℂ Complex.digamma U :=
    (hg.deriv hU).div hg (fun _ hs => Complex.Gamma_ne_zero_of_re_pos hs)
  exact (hd.differentiableAt (hU.mem_nhds (by simpa [U] using ha))).hasDerivAt.real_of_complex

noncomputable def lateralRealSlope {r : ℕ} (A : Fin (r - 1) → ℝ)
    (z : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  r * (Complex.digamma ((1 - u : ℝ) : ℂ)).re -
    (∑ i, (Complex.digamma ((A i * n - u + 1 : ℝ) : ℂ)).re) - Real.log z

theorem hasDerivAt_lateralRealLog {r : ℕ} {A : Fin (r - 1) → ℝ}
    (hA : ∀ i, 0 < A i) (b n : ℕ) (z : ℝ) {u : ℝ} (hu : u < 1) :
    HasDerivAt (fun t : ℝ => Real.log ‖signedKernel (-1) r b A z 0 n (t : ℂ)‖)
      (lateralRealSlope A z n u) u := by
  have h := Analytic.hasDerivAt_log_norm_comp
    (isOpen_lt Complex.continuous_re continuous_const)
    (fun x hx => (differentiableAt_lateralKernel hA b z n hx).differentiableWithinAt)
    (fun x hx => lateralKernel_ne_zero_of_re_lt_one hA b z n hx)
    (show HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u from Complex.ofRealCLM.hasDerivAt)
    (show (u : ℂ).re < 1 by simpa using hu)
  rw [one_mul, logDeriv_lateralKernel_of_re_lt_one hA b z n (by simpa using hu)] at h
  simpa [lateralRealSlope, Complex.sub_re, Complex.mul_re, Complex.re_sum,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul] using h

theorem lateralRealSlope_hasDerivAt {r : ℕ} {A : Fin (r - 1) → ℝ}
    (hA : ∀ i, 0 < A i) {n : ℕ} (_hn : 0 ≤ (n : ℝ)) (z : ℝ) {u : ℝ} (hu : u < 1) :
    HasDerivAt (lateralRealSlope A z n)
      (-(r : ℝ) * (deriv Complex.digamma ((1 - u : ℝ) : ℂ)).re +
        ∑ i, (deriv Complex.digamma ((A i * n - u + 1 : ℝ) : ℂ)).re) u := by
  have hbase := (hasDerivAt_re_digamma (show 0 < 1 - u by linarith)).comp u
    ((hasDerivAt_id u).const_sub 1)
  have hterm (i : Fin (r - 1)) := (hasDerivAt_re_digamma
    (show 0 < A i * n - u + 1 by nlinarith [hA i])).comp u
      (((hasDerivAt_id u).const_sub (A i * n)).add_const 1)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  have h := ((hbase.const_mul (r : ℝ)).fun_sub hsum).sub_const (Real.log z)
  convert h using 1
  · funext t
    simp [lateralRealSlope, id_eq]
  · simp [mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]

theorem lateralRealSlope_deriv_le {r : ℕ} (hr : 0 < r) {A : Fin (r - 1) → ℝ}
    (hA : ∀ i, 0 < A i) (n : ℕ) (z : ℝ) {u : ℝ} (hu : u < 1) :
    deriv (lateralRealSlope A z n) u ≤ -(1 - u)⁻¹ := by
  rw [(lateralRealSlope_hasDerivAt hA (Nat.cast_nonneg n) z hu).deriv]
  have hpos := Analytic.inv_le_trigamma_re (show 0 < 1 - u by linarith)
  have hbound := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (r - 1))))
    (fun i _ => Analytic.trigamma_re_antitone (show 0 < 1 - u by linarith)
      (show 1 - u ≤ A i * n - u + 1 by nlinarith [hA i, Nat.cast_nonneg (α := ℝ) n]))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one] at hbound
  linarith

/-- A bound on the real logarithm using the curvature on the entire interval
between the real saddle and the evaluation point. -/
theorem lateral_real_log_envelope {r : ℕ} (hr : 0 < r)
    {A : Fin (r - 1) → ℝ} (hA : ∀ i, 0 < A i) (b n : ℕ) (z : ℝ)
    {a u : ℝ} (ha : a < 1) (hu : u < 1) (hzero : lateralRealSlope A z n a = 0) :
    Real.log ‖signedKernel (-1) r b A z 0 n (u : ℂ)‖ -
      Real.log ‖signedKernel (-1) r b A z 0 n (a : ℂ)‖ ≤
      -(u - a) ^ 2 / (2 * (1 - a + |u - a|)) := by
  let F (t : ℝ) := Real.log ‖signedKernel (-1) r b A z 0 n (t : ℂ)‖
  let c := (1 - a + |u - a|)⁻¹
  let G (t : ℝ) := F t + c / 2 * (t - a) ^ 2
  have hc : 0 < 1 - a + |u - a| := by linarith [abs_nonneg (u - a)]
  have hmem (t : ℝ) (ht : t ∈ uIcc a u) : t < 1 := ht.2.trans_lt (max_lt ha hu)
  have hD (t : ℝ) (ht : t < 1) :
      HasDerivAt G (lateralRealSlope A z n t + c * (t - a)) t := by
    have hh := (hasDerivAt_lateralRealLog hA b n z ht).fun_add
      ((((hasDerivAt_id t).sub_const a).pow 2).const_mul (c / 2))
    convert hh using 1
    · funext w
      simp [G, F, Pi.pow_apply]
    · norm_num [id_eq]
      ring
  have hDD (t : ℝ) (ht : t < 1) :
      HasDerivAt (deriv G) (deriv (lateralRealSlope A z n) t + c) t := by
    have he : deriv G =ᶠ[𝓝 t] fun v => lateralRealSlope A z n v + c * (v - a) :=
      (gt_mem_nhds ht).mono fun v hv => (hD v hv).deriv
    have h := ((lateralRealSlope_hasDerivAt hA (Nat.cast_nonneg n) z ht).differentiableAt.hasDerivAt).fun_add
      (((hasDerivAt_id t).sub_const a).const_mul c)
    exact (by simpa only [mul_one, id_eq] using h : HasDerivAt
      (fun v => lateralRealSlope A z n v + c * (v - a))
      (deriv (lateralRealSlope A z n) t + c) t).congr_of_eventuallyEq he
  have hcon : ConcaveOn ℝ (uIcc a u) G := by
    apply concaveOn_of_deriv2_nonpos' (convex_uIcc a u)
    · exact fun t ht => (hD t (hmem t ht)).differentiableAt.differentiableWithinAt
    · exact fun t ht => (hDD t (hmem t ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      change deriv (deriv G) t ≤ 0
      rw [(hDD t (hmem t ht)).deriv]
      have hdist : a - |u - a| ≤ t := by
        rcases le_total a u with hau | hua
        · have hh := ht.1
          rw [min_eq_left hau] at hh
          linarith [abs_nonneg (u - a)]
        · have hh := ht.1
          rw [min_eq_right hua] at hh
          linarith [neg_le_abs (u - a)]
      have hinv : c ≤ (1 - t)⁻¹ :=
        inv_anti₀ (by linarith [hmem t ht]) (by linarith)
      linarith [lateralRealSlope_deriv_le hr hA n z (hmem t ht), hinv]
  have hGa : HasDerivAt G 0 a := by simpa [hzero] using hD a ha
  have hG : G u ≤ G a := by
    rcases lt_trichotomy a u with h | rfl | h
    · have hb := hcon.slope_le_of_hasDerivAt left_mem_uIcc right_mem_uIcc h hGa
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h), zero_mul, sub_nonpos] at hb
      exact hb
    · rfl
    · have hb := hcon.le_slope_of_hasDerivAt right_mem_uIcc left_mem_uIcc h hGa
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h), zero_mul, sub_nonneg] at hb
      exact hb
  dsimp [G, c, F] at hG
  rw [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hG
  rw [div_eq_mul_inv, mul_inv]
  linarith

namespace LateralLocalData

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} (D : LateralLocalData r A z)

/-- The exact reflected saddle in the unscaled real variable. -/
noncomputable def realSaddlePoint (n : ℕ) : ℝ :=
  largeScale r (D.localData.index n) * (D.localData.center n).re

theorem eventually_realSaddlePoint_stationary (_hA : ∀ i, 0 < A i) :
    ∀ᶠ n : ℕ in atTop, lateralRealSlope A z (D.localData.index n) (D.realSaddlePoint n) = 0 := by
  filter_upwards [D.eventually_center_real] with n hn
  have h := D.family.equation_zero (n + D.localData.shift : ℕ)
  change signedSaddleEquation (-1) r A z 0 (D.localData.index n) (D.localData.center n) = 0 at h
  have he := congrArg Complex.re h
  rw [hn] at he
  simpa [lateralRealSlope, realSaddlePoint, signedSaddleEquation, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.sub_re, Complex.mul_re, Complex.re_sum] using he

theorem eventually_realSaddlePoint_envelope (hr : 0 < r) (hA : ∀ i, 0 < A i) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, u < 1 →
      ‖signedKernel (-1) r b A z 0 (D.localData.index n) u‖ ≤
        ‖D.saddleKernel b n‖ * Real.exp
        (-(u - D.realSaddlePoint n) ^ 2 /
          (2 * (1 - D.realSaddlePoint n + |u - D.realSaddlePoint n|))) := by
  filter_upwards [D.eventually_center_real, D.eventually_realSaddlePoint_stationary hA]
    with n hn hz u hu
  have ha : D.realSaddlePoint n < 1 := by
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (D.center_re_neg n).le).trans_lt zero_lt_one
  have hb := lateral_real_log_envelope hr hA b (D.localData.index n) z ha hu hz
  have he : (largeScale r (D.localData.index n) : ℂ) * D.localData.center n =
      (D.realSaddlePoint n : ℂ) := by
    rw [hn, realSaddlePoint, Complex.ofReal_mul]
  have hs : D.saddleKernel b n =
      signedKernel (-1) r b A z 0 (D.localData.index n) (D.realSaddlePoint n : ℂ) := by
    dsimp only [saddleKernel, CompactSaddleFamily.LocalParabolicData.saddleKernel]
    rw [he]
  rw [← hs] at hb
  rw [← Real.exp_log (norm_pos_iff.mpr (D.saddleKernel_ne_zero hA b n)), ← Real.exp_add]
  exact (Real.le_exp_log _).trans (Real.exp_le_exp.mpr (by linarith))

end LateralLocalData
end ThisWork
