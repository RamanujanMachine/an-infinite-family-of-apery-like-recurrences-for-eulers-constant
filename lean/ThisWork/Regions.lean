module

public import ThisWork.Kernel

/-! Neighborhoods within a prescribed open set, separated from the cut
in either Gamma chart by a positive real or imaginary margin. -/

@[expose] public section
namespace ThisWork

open Set Metric

theorem region_mem_slitPlane {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) {s : ℂ}
    (hs : κ ≤ s.re ∨ η ≤ |s.im|) : s ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  exact hs.elim (fun h => Or.inl (hκ.trans_le h)) (fun h => Or.inr (abs_pos.mp (hη.trans_le h)))

theorem exists_local_slit_region {ε : ℤ} {ζ : ℂ}
    (hζ : (ε : ℂ) * ζ ∈ Complex.slitPlane) {V : Set ℂ} (hV : IsOpen V) (hζV : ζ ∈ V) :
    ∃ δ > 0, ∃ κ > 0, ∃ η > 0, ∃ M ≥ 0, closedBall ζ δ ⊆ V ∧
      ∀ s ∈ closedBall ζ δ, ‖s‖ ≤ M ∧ (κ ≤ ((ε : ℂ) * s).re ∨ η ≤ |((ε : ℂ) * s).im|) := by
  have hp : ∃ κ > 0, ∃ η > 0, κ < ((ε : ℂ) * ζ).re ∨ η < |((ε : ℂ) * ζ).im| := by
    rcases Complex.mem_slitPlane_iff.mp hζ with hre | him
    · exact ⟨_, half_pos hre, 1, zero_lt_one, Or.inl (half_lt_self hre)⟩
    · have hi := abs_pos.mpr him
      exact ⟨1, zero_lt_one, _, half_pos hi, Or.inr (half_lt_self hi)⟩
  obtain ⟨κ, hκ, η, hη, hcenter⟩ := hp
  let U : Set ℂ := ({s | κ < ((ε : ℂ) * s).re ∨ η < |((ε : ℂ) * s).im|} ∩ ball ζ 1) ∩ V
  have hU : IsOpen U := (((isOpen_lt continuous_const
    (show Continuous (fun s : ℂ => ((ε : ℂ) * s).re) by fun_prop)).union
    (isOpen_lt continuous_const (show Continuous (fun s : ℂ => |((ε : ℂ) * s).im|) by fun_prop))).inter isOpen_ball).inter hV
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU ζ ⟨⟨hcenter, mem_ball_self zero_lt_one⟩, hζV⟩
  have hsub : closedBall ζ (δ / 2) ⊆ ball ζ δ := closedBall_subset_ball (half_lt_self hδ)
  refine ⟨δ / 2, half_pos hδ, κ, hκ, η, hη, ‖ζ‖ + 1, by positivity,
    (fun _ hs => (hball (hsub hs)).2), ?_⟩
  intro s hs
  have hu := (hball (hsub hs)).1
  refine ⟨?_, hu.1.imp le_of_lt le_of_lt⟩
  have hd : ‖s - ζ‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hu.2
  calc
    ‖s‖ = ‖(s - ζ) + ζ‖ := by rw [sub_add_cancel]
    _ ≤ ‖s - ζ‖ + ‖ζ‖ := norm_add_le _ _
    _ ≤ _ := by linarith

end ThisWork
