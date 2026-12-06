module

public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Internal.Section5ReducedIdentityIntegrability

/-! # Reduced weak equation from the combined identity

The frozen predicate `section5_is_reduced_solution` splits the combined weak identity into four
separate integrability clauses plus the identity. Every clause is proved here from the L²
hypotheses on `F`, `G₁`, the H¹ pair `u`, and local integrability of `G₂`; the identity is the
hypothesis up to reassociation. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))

/-- The frozen reduced-solution predicate follows from the combined weak identity. -/
theorem section5_reduced_from_combined_identity : ∀ (d : ℕ) (R ε μ γ : ℝ),
  0 < R → ∀ (hε : 0 < ε) (hμ : 0 < μ) (hγ : 0 < γ),
  let B : O d := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  ∀ (u : ↥(Sobolev.h1_subspace B)) (F : E d → E d) (G₁ G₂ : E d → ℝ),
  MemLp F 2 (volume.restrict (Metric.ball 0 R)) →
  MemLp G₁ 2 (volume.restrict (Metric.ball 0 R)) →
  LocallyIntegrableOn G₂ (Metric.ball 0 R) volume →
  (∀ ψ : E d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Metric.ball 0 R →
    (∫ t, (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • u.val.snd t - F t)
      ∂volume.restrict (Metric.ball 0 R)) +
    (∫ t, (2 * γ⁻¹ * u.val.fst t + G₁ t + G₂ t) * ψ t
      ∂volume.restrict (Metric.ball 0 R)) = 0) →
  section5_is_reduced_solution B ε μ γ hε hμ hγ u F (fun t => G₁ t + G₂ t) := by
  intro d R ε μ γ hR hε hμ hγ B u F G₁ G₂ hF hG₁ hG₂ hid
  have hFint := section5_integrable_of_memLp_ball hF
  have hG₁int := section5_integrable_of_memLp_ball hG₁
  unfold section5_is_reduced_solution
  refine ⟨IntegrableOn.locallyIntegrableOn hFint,
    (IntegrableOn.locallyIntegrableOn hG₁int).add hG₂, fun ψ hψ hc hsub => ?_⟩
  have h1 := section5_integrable_fderiv_apply_smul (R := R) hψ hc
    (a := fun t => ε + μ * ‖t‖ ^ 2) (by fun_prop) (Ca := ε + μ * R ^ 2)
    (fun t ht => by
      have ht' : ‖t‖ < R := by simpa using ht
      have : ‖t‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht'.le 2
      rw [abs_of_nonneg (by positivity)]
      nlinarith) (Lp.memLp u.val.snd)
  have h2 : Integrable (fun t => (fderiv ℝ ψ t) (F t))
      (volume.restrict (Metric.ball (0 : E d) R)) := by
    simpa using section5_integrable_fderiv_apply_smul (R := R) hψ hc (a := fun _ => (1 : ℝ))
      continuous_const (Ca := 1) (fun t _ => by simp) hF
  have h3 := section5_integrable_memLp_mul_test hψ hc
    ((Lp.memLp u.val.fst).const_mul (2 * γ⁻¹))
  have h4 : Integrable (fun t => (G₁ t + G₂ t) * ψ t)
      (volume.restrict (Metric.ball (0 : E d) R)) := by
    simp only [add_mul]
    exact (section5_integrable_memLp_mul_test hψ hc hG₁).add
      (section5_integrable_locallyIntegrableOn_mul_test hψ hc hsub hG₂)
  have h5 := hid ψ hψ hc hsub
  simp only [add_assoc] at h5
  exact ⟨h1, h2, h3, h4, h5⟩

end PaperFormalization.Internal

end
