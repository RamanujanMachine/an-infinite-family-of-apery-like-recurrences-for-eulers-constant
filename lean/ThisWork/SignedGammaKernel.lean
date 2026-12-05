module

public import ThisWork.Definitions
public import ThisWork.PoleFree
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-! One regular Gamma kernel in two analytic charts. Only the sign and
affine Gamma argument change; product calculus is independent of the chart. -/

@[expose] public section
namespace ThisWork

open Set

noncomputable def gammaArgument (ε : ℤ) (x : ℂ) : ℂ :=
  (ε : ℂ) * x + (1 - (ε : ℂ)) / 2

@[simp] theorem gammaArgument_one (x : ℂ) : gammaArgument 1 x = x := by simp [gammaArgument]

@[simp] theorem gammaArgument_neg_one (x : ℂ) : gammaArgument (-1) x = 1 - x := by
  norm_num [gammaArgument]
  ring

theorem gammaArgument_mem_slitPlane {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {x : ℂ} (hx : (ε : ℂ) * x ∈ Complex.slitPlane) :
    gammaArgument ε x ∈ Complex.slitPlane := by
  rcases hε with rfl | rfl
  · simpa using hx
  · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, Complex.mem_slitPlane_iff,
      Complex.neg_re, Complex.neg_im, neg_ne_zero] at hx
    rw [gammaArgument_neg_one, Complex.mem_slitPlane_iff]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero]
    exact hx.imp (fun h => by linarith) id

noncomputable def signedKernel (ε : ℤ) (r b : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ)
    (j : ℤ) (n : ℕ) (x : ℂ) : ℂ :=
  Complex.Gamma (gammaArgument ε x) ^ (ε * (r : ℤ)) *
    (∏ i, Complex.Gamma ((A i : ℂ) * n - x + 1)) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * j * x) *
    Complex.exp ((Real.log z : ℂ) * ((b : ℂ) * n - x))

def signedKernelDomain (ε : ℤ) (r : ℕ) (A : Fin (r - 1) → ℝ) (n : ℕ) : Set ℂ :=
  {x | gammaArgument ε x ∈ Complex.slitPlane ∧ ∀ i, 0 < ((A i : ℂ) * n - x + 1).re}

theorem isOpen_signedKernelDomain (ε : ℤ) (r : ℕ) (A : Fin (r - 1) → ℝ) (n : ℕ) :
    IsOpen (signedKernelDomain ε r A n) := by
  have h : IsOpen ((gammaArgument ε) ⁻¹' Complex.slitPlane ∩
      ⋂ i, {x : ℂ | 0 < ((A i : ℂ) * n - x + 1).re}) :=
    (Complex.isOpen_slitPlane.preimage (by unfold gammaArgument; fun_prop)).inter
      (isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (by fun_prop)))
  convert h using 1
  ext x
  simp only [signedKernelDomain, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]

theorem kernel_eq_signedKernel (r b : ℕ) (A : Fin (r - 1) → ℝ) (z : ℝ) (j : ℤ) (n : ℕ) :
    kernel r b A z j n = signedKernel 1 r b A z j n := by
  funext x
  simp [kernel, signedKernel, gammaArgument]

theorem signedKernel_ne_zero {ε : ℤ} {r : ℕ} {A : Fin (r - 1) → ℝ}
    (b : ℕ) (z : ℝ) (j : ℤ) (n : ℕ) {x : ℂ}
    (hl : gammaArgument ε x ∈ Complex.slitPlane)
    (hu : ∀ i, 0 < ((A i : ℂ) * n - x + 1).re) :
    signedKernel ε r b A z j n x ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (zpow_ne_zero _ (Complex.Gamma_ne_zero (Analytic.not_neg_nat_of_mem_slitPlane hl)))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.Gamma_ne_zero_of_re_pos (hu i))))
    (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)

theorem differentiableAt_signedKernel {ε : ℤ} {r : ℕ} {A : Fin (r - 1) → ℝ}
    (b : ℕ) (z : ℝ) (j : ℤ) (n : ℕ) {x : ℂ}
    (hl : gammaArgument ε x ∈ Complex.slitPlane)
    (hu : ∀ i, 0 < ((A i : ℂ) * n - x + 1).re) :
    DifferentiableAt ℂ (signedKernel ε r b A z j n) x := by
  have hΓ := (Complex.differentiableAt_Gamma (gammaArgument ε x)
    (Analytic.not_neg_nat_of_mem_slitPlane hl)).comp x
      (show DifferentiableAt ℂ (gammaArgument ε) x by unfold gammaArgument; fun_prop)
  have hp := DifferentiableAt.fun_finsetProd (u := Finset.univ) (fun i _ =>
    (Complex.hasDerivAt_Gamma_of_re_pos (hu i)).differentiableAt.comp x
      (show DifferentiableAt ℂ (fun t : ℂ => (A i : ℂ) * n - t + 1) x by fun_prop))
  exact (((hΓ.zpow (Or.inl (Complex.Gamma_ne_zero (Analytic.not_neg_nat_of_mem_slitPlane hl)))).mul hp).mul
    (by fun_prop)).mul (by fun_prop)

theorem logDeriv_upperProduct_of_re_pos {r : ℕ} {A : Fin (r - 1) → ℝ} {n : ℕ} {x : ℂ}
    (hx : ∀ i, 0 < ((A i : ℂ) * n - x + 1).re) :
    logDeriv (fun t : ℂ => ∏ i, Complex.Gamma ((A i : ℂ) * n - t + 1)) x =
      -∑ i, Complex.digamma ((A i : ℂ) * n - x + 1) := by
  have ha (i : Fin (r - 1)) :
      HasDerivAt (fun t : ℂ => (A i : ℂ) * n - t + 1) (-1) x := by
    simpa only [Pi.sub_def, id_eq, zero_sub] using
      ((hasDerivAt_const x ((A i : ℂ) * n)).sub (hasDerivAt_id x)).add_const 1
  have hd (i : Fin (r - 1)) :
      DifferentiableAt ℂ (fun t : ℂ => Complex.Gamma ((A i : ℂ) * n - t + 1)) x :=
    (Complex.hasDerivAt_Gamma_of_re_pos (hx i)).differentiableAt.comp x
      (ha i).differentiableAt
  rw [logDeriv_fun_prod (f := fun i => fun t : ℂ => Complex.Gamma ((A i : ℂ) * n - t + 1))
    (fun i _ => Complex.Gamma_ne_zero_of_re_pos (hx i))
    (fun i _ => hd i), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [neg_one_mul] using (ha i).logDeriv_Gamma
    (Analytic.not_neg_nat_of_mem_slitPlane
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hx i))))


theorem logDeriv_signedKernel {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {r : ℕ} {A : Fin (r - 1) → ℝ} (b : ℕ) (z : ℝ) (j : ℤ) (n : ℕ) {x : ℂ}
    (hl : gammaArgument ε x ∈ Complex.slitPlane)
    (hu : ∀ i, 0 < ((A i : ℂ) * n - x + 1).re) :
    logDeriv (signedKernel ε r b A z j n) x =
      (r : ℂ) * Complex.digamma (gammaArgument ε x) -
        (∑ i, Complex.digamma ((A i : ℂ) * n - x + 1)) +
        2 * (Real.pi : ℂ) * Complex.I * j - (Real.log z : ℂ) := by
  let l : ℂ → ℂ := fun t => Complex.Gamma (gammaArgument ε t) ^ (ε * (r : ℤ))
  let g : ℂ → ℂ := fun t => ∏ i, Complex.Gamma ((A i : ℂ) * n - t + 1)
  let τ : ℂ := 2 * (Real.pi : ℂ) * Complex.I * j
  let e : ℂ → ℂ := fun t => τ * t + (Real.log z : ℂ) * ((b : ℂ) * n - t)
  have ha : HasDerivAt (gammaArgument ε) (ε : ℂ) x := by
    change HasDerivAt (fun t : ℂ => (ε : ℂ) * t + (1 - (ε : ℂ)) / 2) (ε : ℂ) x
    simpa only [mul_one, id_eq] using
      ((hasDerivAt_id x).const_mul (ε : ℂ)).add_const ((1 - (ε : ℂ)) / 2)
  have hΓ : DifferentiableAt ℂ (fun t => Complex.Gamma (gammaArgument ε t)) x :=
    (Complex.differentiableAt_Gamma (gammaArgument ε x)
      (Analytic.not_neg_nat_of_mem_slitPlane hl)).comp x ha.differentiableAt
  have hnΓ := Complex.Gamma_ne_zero (Analytic.not_neg_nat_of_mem_slitPlane hl)
  have hnl : l x ≠ 0 := zpow_ne_zero _ hnΓ
  have hdl : DifferentiableAt ℂ l x := hΓ.zpow (Or.inl hnΓ)
  have hng : g x ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.Gamma_ne_zero_of_re_pos (hu i))
  have hdg : DifferentiableAt ℂ g x := DifferentiableAt.fun_finsetProd (fun i _ =>
    (Complex.hasDerivAt_Gamma_of_re_pos (hu i)).differentiableAt.comp x (by fun_prop))
  have hde : HasDerivAt e (τ - (Real.log z : ℂ)) x := by
    convert ((hasDerivAt_id x).const_mul τ).add
      (((hasDerivAt_const x ((b : ℂ) * n)).sub (hasDerivAt_id x)).const_mul (Real.log z : ℂ)) using 1
    · rfl
    · ring
  have he : signedKernel ε r b A z j n = fun t => l t * g t * Complex.exp (e t) := by
    funext t
    simp only [signedKernel, l, g, e, τ, Complex.exp_add]
    ring
  have hlow : logDeriv l x = (r : ℂ) * Complex.digamma (gammaArgument ε x) := by
    rw [show l = (fun t => Complex.Gamma (gammaArgument ε t) ^ (ε * (r : ℤ))) from rfl,
      logDeriv_fun_zpow hΓ, ha.logDeriv_Gamma (Analytic.not_neg_nat_of_mem_slitPlane hl)]
    rcases hε with rfl | rfl <;> push_cast <;> ring
  rw [he, logDeriv_fun_mul (f := fun t => l t * g t) (g := fun t => Complex.exp (e t)) x (mul_ne_zero hnl hng) (Complex.exp_ne_zero _)
      (hdl.mul hdg) hde.cexp.differentiableAt,
    logDeriv_fun_mul (f := l) (g := g) x hnl hng hdl hdg, hlow, logDeriv_upperProduct_of_re_pos hu,
    logDeriv_apply, hde.cexp.deriv]
  rw [mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  dsimp only [τ]
  ring

theorem log_norm_signedKernel {ε : ℤ} {r : ℕ} {A : Fin (r - 1) → ℝ}
    (b : ℕ) (z : ℝ) (j : ℤ) (n : ℕ) {x : ℂ}
    (hl : gammaArgument ε x ∈ Complex.slitPlane)
    (hu : ∀ i, 0 < ((A i : ℂ) * n - x + 1).re) :
    Real.log ‖signedKernel ε r b A z j n x‖ =
      (ε : ℝ) * (r : ℝ) * Real.log ‖Complex.Gamma (gammaArgument ε x)‖ +
      (∑ i, Real.log ‖Complex.Gamma ((A i : ℂ) * n - x + 1)‖) +
      (2 * (Real.pi : ℂ) * Complex.I * j * x).re +
      ((Real.log z : ℂ) * ((b : ℂ) * n - x)).re := by
  have h₀ := norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero (Analytic.not_neg_nat_of_mem_slitPlane hl))
  have hi (i : Fin (r - 1)) := norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (hu i))
  simp only [signedKernel, norm_mul, norm_zpow, norm_prod, Complex.norm_exp]
  rw [Real.log_mul (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ h₀)
    (Finset.prod_ne_zero_iff.mpr (fun i _ => hi i))) (Real.exp_ne_zero _)) (Real.exp_ne_zero _),
    Real.log_mul (mul_ne_zero (zpow_ne_zero _ h₀) (Finset.prod_ne_zero_iff.mpr (fun i _ => hi i)))
      (Real.exp_ne_zero _),
    Real.log_mul (zpow_ne_zero _ h₀) (Finset.prod_ne_zero_iff.mpr (fun i _ => hi i)),
    Real.log_zpow, Real.log_prod (fun i _ => hi i), Real.log_exp, Real.log_exp]
  push_cast
  ring

end ThisWork
