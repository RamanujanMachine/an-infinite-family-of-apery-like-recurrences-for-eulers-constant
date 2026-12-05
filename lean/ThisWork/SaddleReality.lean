module

public import ThisWork.CompactSaddles

/-! Reality of a saddle follows from conjugation symmetry and uniqueness
near its limiting simple zero. -/

@[expose] public section
namespace ThisWork.CompactSaddleFamily

open Set Filter Metric
open scoped Topology OnePoint ComplexConjugate

variable {r : ℕ} {A : Fin (r - 1) → ℝ} {z : ℝ} {j : ℤ} {ζ : ℂ} {δ : ℝ}
    {equation : ℕ → ℂ → OnePoint ℕ → ℂ}
    (S : CompactSaddleFamily r A z j ζ δ equation)

theorem eventually_saddle_real (hζ : conj ζ = ζ)
    (hconj : ∀ n : ℕ, ∀ s : ℂ,
      equation S.firstIndex (conj s) n = conj (equation S.firstIndex s n)) :
    ∀ᶠ n : ℕ in atTop, (S.saddle n).im = 0 := by
  have hNat : Tendsto (fun n : ℕ => (n : OnePoint ℕ)) atTop (𝓝 ∞) :=
    (OnePoint.continuous_iff_from_nat id).mp continuous_id
  have hp := Neuschel.tendstoLocallyUniformlyOn_family isOpen_ball S.continuous_equation ∞
  have hlim : TendstoLocallyUniformlyOn (fun n : ℕ => fun s => equation S.firstIndex s n)
      (fun s => equation S.firstIndex s ∞) atTop (ball ζ δ) := by
    intro U hU x hx
    obtain ⟨V, hV, hb⟩ := hp U hU x hx
    exact ⟨V, hV, hNat.eventually hb⟩
  have hz : equation S.firstIndex ζ ∞ = 0 := by
    simpa only [S.saddle_limit] using S.equation_zero ∞
  have hd : deriv (fun s => equation S.firstIndex s ∞) ζ ≠ 0 := by
    simpa only [S.saddle_limit] using S.equation_simple ∞
  obtain ⟨d, hdpos, _, hb⟩ := Analytic.eventually_approximates_simple_zero isOpen_ball
    (mem_ball_self S.radius_pos) (Eventually.of_forall (fun n : ℕ => S.holomorphic_equation n))
    (S.holomorphic_equation ∞) hlim hz hd
  have hs : Tendsto (fun n : ℕ => S.saddle n) atTop (𝓝 ζ) := by
    simpa only [S.saddle_limit] using
      (OnePoint.continuous_iff_from_nat S.saddle).mp S.saddle.continuous
  filter_upwards [hb, hs.eventually (ball_mem_nhds ζ hdpos)] with n hn hsn
  have hc : conj (S.saddle n) ∈ ball ζ d := by
    change dist (conj (S.saddle n)) ζ < d
    calc
      _ = dist (conj (S.saddle n)) (conj ζ) := by rw [hζ]
      _ = dist (S.saddle n) ζ := Complex.dist_conj_conj _ _
      _ < d := hsn
  have hzconj : equation S.firstIndex (conj (S.saddle n)) n = 0 := by
    rw [hconj, S.equation_zero]
    simp
  have he := hn.1.injOn (f' := ContinuousLinearEquiv.refl ℂ ℂ) (Or.inr (by norm_num))
    hc hsn (by simp only [hzconj, S.equation_zero, zero_div])
  exact Complex.conj_eq_iff_im.mp he

end ThisWork.CompactSaddleFamily
