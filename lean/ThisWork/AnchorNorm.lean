module

public import ThisWork.SignedKernelNorm
public import ThisWork.KernelApproximation
public import ThisWork.HankelTails
public import ThisWork.ErrorScale

/-! Absolute normalization at a positive real anchor. Off-cut saddles can
then be reached by integrating the exact logarithmic derivative. -/

@[expose] public section
namespace ThisWork

open Set Filter Metric
open scoped Topology

/-- Real Stirling at a positive anchor in either signed Gamma chart. -/
theorem uniform_log_norm_signedKernel_anchor {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {r : ℕ} (hr : 3 ≤ r) {A : Fin (r - 1) → ℝ} {z q : ℝ} (hA : ∀ i, 0 < A i)
    (hz : 0 < z) (hq : 0 < q) (b : ℕ) (j : ℤ) :
    ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      |Real.log ‖signedKernel ε r b A z j n
        ((largeScale r n : ℂ) * ((ε : ℂ) * (q : ℂ)))‖ -
        Real.log (commonScale r b A z n) -
        largeScale r n * (signedPhase ε r A z j ((ε : ℂ) * q)).re| ≤
          C * (largeScale r n * smallParameter r n) := by
  let s := (ε : ℂ) * (q : ℂ)
  have hs : (ε : ℂ) * s = (q : ℂ) := by rcases hε with rfl | rfl <;> simp [s]
  have hsn : ‖s‖ = q := by
    rcases hε with rfl | rfl <;> simp [s, hq.le]
  have hεn : |(ε : ℝ)| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hcoef : |(1 - (ε : ℝ)) / 2| ≤ 1 := by rcases hε with rfl | rfl <;> norm_num
  have hslit : (ε : ℂ) * s ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa [hs] using hq))
  obtain ⟨G, hG, hg⟩ := Analytic.uniform_scaled_gammaNormError_right hq hq
  have hu (i : Fin (r - 1)) := uniform_rightGammaNormError (show 1 ≤ r by omega) (hA i) hq
  choose C hC hb using hu
  let L := (r : ℝ) + 1 + |Real.log q|
  refine ⟨(r : ℝ) * (G * ((r : ℝ) + 1) + L) + ∑ i, C i,
    add_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => hC i)), ?_⟩
  filter_upwards [(largeScale_tendsto (show 1 < r by omega)).eventually hg,
    Filter.eventually_all.mpr hb,
    eventually_scaled_slit_in_signedKernelDomain hε (by omega : 0 < r) hA q,
    eventually_ge_atTop (1 : ℕ)] with n hnG hnC hdom hn1
  let R := largeScale r n
  let E := R * smallParameter r n
  have hR : 0 < R := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n)) _
  have hR1 : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast hn1) (by
    have : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    change 0 ≤ 1 - 1 / (r : ℝ)
    rw [sub_nonneg]
    exact div_le_self zero_le_one this)
  have hE : 1 ≤ E := one_le_errorScale hr hn1
  have hqnorm : ‖(q : ℂ)‖ ≤ q := by rw [Complex.norm_of_nonneg hq.le]
  have hGamma : |Analytic.gammaNormError ((R : ℂ) * (q : ℂ))| ≤
      (G * ((r : ℝ) + 1)) * E := by
    calc
      _ ≤ G * (1 + Real.log R) := hnG.2 q hqnorm (by simp)
      _ ≤ G * (((r : ℝ) + 1) * E) :=
        mul_le_mul_of_nonneg_left (one_add_log_largeScale_le hr hn1) hG
      _ = _ := by ring
  have hlog : |Real.log ‖(R : ℂ) * (q : ℂ)‖| ≤ L * E := by
    rw [norm_mul, Complex.norm_of_nonneg hR.le, Complex.norm_of_nonneg hq.le,
      Real.log_mul hR.ne' hq.ne']
    have hRlog := Real.log_nonneg hR1
    have h₂ : Real.log R ≤ ((r : ℝ) + 1) * E := by
      have h := one_add_log_largeScale_le hr hn1
      change 1 + Real.log R ≤ _ at h
      linarith
    calc
      _ ≤ Real.log R + |Real.log q| := by simpa only [abs_of_nonneg hRlog] using abs_add_le (Real.log R) (Real.log q)
      _ ≤ ((r : ℝ) + 1) * E + |Real.log q| * E := by
        exact add_le_add h₂ (le_mul_of_one_le_right (abs_nonneg _) hE)
      _ = _ := by dsimp [L]; ring
  have hupper : (∑ i, |rightGammaNormError r (A i) n s|) ≤ (∑ i, C i) * E := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => hnC i s hsn.le)
  have hx := hdom s ((Complex.re_le_norm s).trans hsn.le) hslit
  change |Real.log ‖signedKernel ε r b A z j n ((R : ℂ) * s)‖ -
    Real.log (commonScale r b A z n) - R * (signedPhase ε r A z j s).re| ≤ _
  rw [log_norm_signedKernel_error hε (by omega) hA b z hz j (by omega) hslit hx, hs]
  have hmain : |(r : ℝ) * (ε : ℝ) * Analytic.gammaNormError ((R : ℂ) * (q : ℂ))| ≤
      (r : ℝ) * ((G * ((r : ℝ) + 1)) * E) := by
    simpa only [abs_mul, Nat.abs_cast, Int.cast_abs, hεn, mul_one] using
      mul_le_mul_of_nonneg_left hGamma (Nat.cast_nonneg r)
  have hshift : |(r : ℝ) * ((1 - (ε : ℝ)) / 2) * Real.log ‖(R : ℂ) * (q : ℂ)‖| ≤
      (r : ℝ) * (L * E) := by
    rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (mul_le_of_le_one_left (abs_nonneg _) hcoef).trans hlog
  calc
    _ ≤ _ + _ := abs_add_le _ _
    _ ≤ ((r : ℝ) * ((G * ((r : ℝ) + 1)) * E) + (r : ℝ) * (L * E)) + (∑ i, C i) * E :=
      add_le_add ((abs_sub _ _).trans (add_le_add hmain hshift))
        ((Finset.abs_sum_le_sum_abs _ _).trans hupper)
    _ = _ := by ring

theorem uniform_log_norm_kernel_positive_anchor {r : ℕ} (hr : 3 ≤ r)
    {A : Fin (r - 1) → ℝ} {z q : ℝ} (hA : ∀ i, 0 < A i) (hz : 0 < z) (hq : 0 < q)
    (b : ℕ) (j : ℤ) :
    ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      |Real.log ‖kernel r b A z j n ((largeScale r n : ℂ) * (q : ℂ))‖ -
        Real.log (commonScale r b A z n) - largeScale r n * (signedPhase 1 r A z j q).re| ≤
          C * (largeScale r n * smallParameter r n) := by
  simpa only [← kernel_eq_signedKernel, Int.cast_one, one_mul] using
    uniform_log_norm_signedKernel_anchor (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1)
      hr hA hz hq b j

end ThisWork
