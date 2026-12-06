module

public import PaperFormalization.Internal.DongLiNonvacuityGeometry

/-! The literal nonvacuity witness for the Dong–Li identity, with its proposition copied verbatim. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem dongli_candidate_nonvacuity :
  let d : ℕ := 2
  let p : ℝ := 4
  let M : ℝ := 4
  let Ω : PaperFormalization.Internal.dongli_O d :=
    ⟨Metric.ball (0 : PaperFormalization.Internal.dongli_E d) 1, Metric.isOpen_ball⟩
  let V : ℝ := (MeasureTheory.volume (Ω : Set (PaperFormalization.Internal.dongli_E d))).toReal
  let f : Fin d → PaperFormalization.Internal.dongli_E d → ℝ := fun _ _ => 0
  let g : PaperFormalization.Internal.dongli_E d → ℝ := fun _ => 0
  2 ≤ d ∧ (d : ℝ) / ((d : ℝ) - 1) < p ∧ 1 ≤ M ∧
  ∀ θ₀ : ℝ, 0 < θ₀ → ∃ R₀ : ℝ,
    Bornology.IsBounded (Ω : Set (PaperFormalization.Internal.dongli_E d)) ∧
    IsConnected (Ω : Set (PaperFormalization.Internal.dongli_E d)) ∧
    (MeasureTheory.volume (Ω : Set (PaperFormalization.Internal.dongli_E d))).toReal = V ∧
    PaperFormalization.Internal.dongli_lipschitz_domain d M R₀ Ω ∧
    PaperFormalization.Internal.dongli_assumption_identity d M R₀ θ₀ Ω ∧
    ∃ ℓ : PaperFormalization.Internal.dongli_boundary_datum d p Ω, ℓ.val = 0 ∧
      (∀ i, MeasureTheory.MemLp (f i) (ENNReal.ofReal p)
        (MeasureTheory.volume.restrict (Ω : Set (PaperFormalization.Internal.dongli_E d)))) ∧
      MeasureTheory.MemLp g (ENNReal.ofReal (p * d / (p + d)))
        (MeasureTheory.volume.restrict (Ω : Set (PaperFormalization.Internal.dongli_E d))) ∧
      ℓ.val ⟨fun _ => 1, contDiff_const (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
          (E := PaperFormalization.Internal.dongli_E d) (c := (1 : ℝ))⟩ =
        (MeasureTheory.integral (μ := MeasureTheory.volume.restrict
          (Ω : Set (PaperFormalization.Internal.dongli_E d))) g)
 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro θ₀ hθ₀
  have hR := dongli_nonvacuity_radius θ₀ hθ₀
  let R := min (1 / 16 : ℝ) (θ₀ / 16)
  refine ⟨R, Metric.isBounded_ball, Metric.isConnected_ball zero_lt_one, rfl,
    dongli_disk_lipschitz_domain R hR.1 hR.2.1,
    dongli_disk_assumption_identity R θ₀ hR.1 hR.2.1
      (hR.2.2.2 R hR.1 le_rfl), ?_⟩
  exact ⟨dongli_zero_boundary_datum 2 4 _, rfl, fun _ => MemLp.zero,
    MemLp.zero, by simp [dongli_zero_boundary_datum]⟩

end PaperFormalization.Internal

end
