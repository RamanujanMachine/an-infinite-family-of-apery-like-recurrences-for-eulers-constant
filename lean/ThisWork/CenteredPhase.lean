module

public import ThisWork.CompactSaddles
public import ThisWork.PrimitiveTools

/-! Canonical centered primitives for the compact arbitrary-rank saddle
families. The original parameter-family integration machinery is reused. -/

@[expose] public section
namespace ThisWork.CompactSaddleFamily

open Set Filter Metric
open scoped Topology OnePoint

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} {j : ℤ} {ζ : ℂ} {δ : ℝ}
    {equation : ℕ → ℂ → OnePoint ℕ → ℂ}
    (S : CompactSaddleFamily r A z j ζ δ equation)

noncomputable def phase (t : ℂ) (q : OnePoint ℕ) : ℂ :=
  -Neuschel.segmentIntegral (fun u => S.shiftedEquation u q) 0 t

theorem continuous_phase : ContinuousOn (Function.uncurry S.phase) (ball 0 (δ / 2) ×ˢ univ) :=
  (Analytic.continuousOn_segmentIntegral_family S.continuous_shiftedEquation).neg

theorem hasDerivAt_phase {t : ℂ} (ht : t ∈ ball 0 (δ / 2)) (q : OnePoint ℕ) :
    HasDerivAt (fun u => S.phase u q) (-S.shiftedEquation t q) t :=
  (Analytic.hasDerivAt_segmentIntegral_ball (half_pos S.radius_pos)
    (S.differentiableOn_shiftedEquation q) ht).neg

@[simp] theorem phase_zero (q : OnePoint ℕ) : S.phase 0 q = 0 := by
  simp only [phase, Neuschel.segmentIntegral, sub_self, zero_mul, intervalIntegral.integral_zero, neg_zero]

theorem differentiableOn_phase (q : OnePoint ℕ) :
    DifferentiableOn ℂ (fun t => S.phase t q) (ball 0 (δ / 2)) :=
  fun _ ht => (S.hasDerivAt_phase ht q).differentiableAt.differentiableWithinAt

theorem phase_simple_saddle (q : OnePoint ℕ) :
    deriv (fun t => S.phase t q) 0 = 0 ∧ deriv (deriv (fun t => S.phase t q)) 0 ≠ 0 :=
  Analytic.phase_simple_saddle (mem_ball_self (half_pos S.radius_pos))
    (fun _ ht => S.hasDerivAt_phase ht q) (S.shiftedEquation_zero q) (S.shiftedEquation_simple q)

/-- Identify the common local phase with any nonvanishing holomorphic model
having the prescribed logarithmic derivative. -/
theorem eq_phase_of_logDeriv (q : OnePoint ℕ) {F : ℂ → ℂ} {R : ℂ}
    (hR : R ≠ 0) (hf : DifferentiableOn ℂ F (ball ζ δ))
    (hne : ∀ s ∈ ball ζ δ, F s ≠ 0)
    (hQ : ∀ s ∈ ball ζ δ, logDeriv F s = R * equation S.firstIndex s q) :
    ∀ t ∈ ball 0 (δ / 2), F (t + S.saddle q) =
      F (S.saddle q) * Complex.exp (-R * S.phase t q) := by
  have ha : S.saddle q ∈ ball ζ δ :=
    ball_subset_ball (by linarith [S.radius_pos] : δ / 4 ≤ δ) (S.saddle_mem q)
  obtain ⟨p, hp0, hp, hk⟩ := Analytic.exists_normalized_phase_ball ha hR hf hne hQ
  have hcomp : ∀ t ∈ ball 0 (δ / 2),
      HasDerivAt (fun u => p (u + S.saddle q)) (-S.shiftedEquation t q) t := by
    intro t ht
    simpa only [shiftedEquation, Function.comp_def, id_eq, mul_one] using
      (hp _ (S.shifted_mem ht q)).comp t ((hasDerivAt_id t).add_const (S.saddle q))
  have he := Analytic.eq_neg_segmentIntegral_of_derivative (half_pos S.radius_pos)
    (S.differentiableOn_shiftedEquation q) (by simpa only [zero_add] using hp0) hcomp
  intro t ht
  simpa only [phase, he ht] using hk _ (S.shifted_mem ht q)

theorem eventually_signedKernel_eq_phase {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {label : ℤ}
    (S : CompactSaddleFamily r A z label ζ δ (parameterEquation ε r A z j))
    (hr : 0 < r) (hA : ∀ i, 0 < A i)
    (hslit : ∀ s ∈ ball ζ δ, (ε : ℂ) * s ∈ Complex.slitPlane) (b : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ t ∈ ball 0 (δ / 2),
      signedKernel ε r b A z j (k + S.firstIndex)
        ((largeScale r (k + S.firstIndex) : ℂ) * (t + S.saddle k)) =
      signedKernel ε r b A z j (k + S.firstIndex)
        ((largeScale r (k + S.firstIndex) : ℂ) * S.saddle k) *
          Complex.exp (-(largeScale r (k + S.firstIndex) : ℂ) * S.phase t k) := by
  filter_upwards [(tendsto_add_atTop_nat S.firstIndex).eventually
    (eventually_scaled_slit_in_signedKernelDomain hε hr hA (‖ζ‖ + δ)),
    (tendsto_add_atTop_nat S.firstIndex).eventually (eventually_gt_atTop (0 : ℕ))] with k hn hn0
  have hmap : MapsTo (fun s : ℂ => (largeScale r (k + S.firstIndex) : ℂ) * s)
      (ball ζ δ) (signedKernelDomain ε r A (k + S.firstIndex)) := by
    intro s hs
    have hd : ‖s - ζ‖ < δ := by simpa only [mem_ball, dist_eq_norm] using hs
    exact hn s (by linarith [Complex.re_le_norm s, norm_sub_norm_le s ζ]) (hslit s hs)
  apply S.eq_phase_of_logDeriv (k : OnePoint ℕ)
    (F := fun s => signedKernel ε r b A z j (k + S.firstIndex) ((largeScale r (k + S.firstIndex) : ℂ) * s))
    (R := (largeScale r (k + S.firstIndex) : ℂ))
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn0) _).ne')
  · intro s hs
    exact ((differentiableAt_signedKernel b z j (k + S.firstIndex) (hmap hs).1 (hmap hs).2).comp s
      (by fun_prop)).differentiableWithinAt
  · exact fun s hs => signedKernel_ne_zero b z j (k + S.firstIndex) (hmap hs).1 (hmap hs).2
  · intro s hs
    exact logDeriv_scaled_signedKernel hε b z j (k + S.firstIndex) (hmap hs)

end ThisWork.CompactSaddleFamily
