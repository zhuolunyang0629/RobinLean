module

public import PaperFormalization.Frozen.Section5ReducedSolution
import PaperFormalization.Internal.Section5ReducedLinearAux
import PaperFormalization.Internal.Section5ReducedLinearEquation

/-! # Reduced-equation test data for a fixed linear combination -/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev PaperFormalization.Section5
open scoped ContDiff Topology

namespace PaperFormalization.Internal

theorem section5_reduced_linear_test_data
    (d : ℕ) (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (ε μ γ : ℝ) (u v w : ↥(Sobolev.h1_subspace B))
    (F H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G K : EuclideanSpace ℝ (Fin d) → ℝ) (a b : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hfirst : w.val.fst =ᵐ[
      volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))]
      (fun t => a * u.val.fst t + b * v.val.fst t))
    (hsecond : w.val.snd =ᵐ[
      volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))]
      (fun t => a • u.val.snd t + b • v.val.snd t))
    (huq : Integrable (fun t => (fderiv ℝ ψ t)
      ((ε + μ * ‖t‖ ^ 2) • u.val.snd t))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))))
    (huF : Integrable (fun t => (fderiv ℝ ψ t) (F t))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))))
    (hur : Integrable (fun t => (2 * γ⁻¹ * u.val.fst t) * ψ t)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))))
    (huG : Integrable (fun t => G t * ψ t)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))))
    (hequ : (∫ t, (fderiv ℝ ψ t)
      ((ε + μ * ‖t‖ ^ 2) • u.val.snd t - F t)
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) +
      (∫ t, (2 * γ⁻¹ * u.val.fst t + G t) * ψ t
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) = 0)
    (hvq : Integrable (fun t => (fderiv ℝ ψ t)
      ((ε + μ * ‖t‖ ^ 2) • v.val.snd t))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))))
    (hvH : Integrable (fun t => (fderiv ℝ ψ t) (H t))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))))
    (hvr : Integrable (fun t => (2 * γ⁻¹ * v.val.fst t) * ψ t)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))))
    (hvK : Integrable (fun t => K t * ψ t)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))))
    (heqv : (∫ t, (fderiv ℝ ψ t)
      ((ε + μ * ‖t‖ ^ 2) • v.val.snd t - H t)
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) +
      (∫ t, (2 * γ⁻¹ * v.val.fst t + K t) * ψ t
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) = 0) :
    Integrable (fun t => (fderiv ℝ ψ t)
      ((ε + μ * ‖t‖ ^ 2) • w.val.snd t))
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) ∧
    Integrable (fun t => (fderiv ℝ ψ t) (a • F t + b • H t))
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) ∧
    Integrable (fun t => (2 * γ⁻¹ * w.val.fst t) * ψ t)
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) ∧
    Integrable (fun t => (a * G t + b * K t) * ψ t)
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (∫ t, (fderiv ℝ ψ t)
      ((ε + μ * ‖t‖ ^ 2) • w.val.snd t - (a • F t + b • H t))
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) +
    (∫ t, (2 * γ⁻¹ * w.val.fst t + (a * G t + b * K t)) * ψ t
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  rcases section5_reduced_linear_test_integrability d B ε μ γ u v w F H G K a b ψ
      hfirst hsecond huq huF hur huG hvq hvH hvr hvK with
    ⟨hiq, hiF, hir, hiG⟩
  have hdiffIntegral := section5_reduced_linear_diff_integral d B ε μ u v w F H a b ψ
    hsecond huq huF hvq hvH
  have htestIntegral := section5_reduced_linear_robin_integral d B γ u v w G K a b ψ
    hfirst hur huG hvr hvK
  refine ⟨hiq, hiF, hir, hiG, ?_⟩
  rw [hdiffIntegral, htestIntegral]
  exact section5_reduced_linear_weighted_zero a b
    (∫ t, (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • u.val.snd t - F t)
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d))))
    (∫ t, (2 * γ⁻¹ * u.val.fst t + G t) * ψ t
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d))))
    (∫ t, (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • v.val.snd t - H t)
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d))))
    (∫ t, (2 * γ⁻¹ * v.val.fst t + K t) * ψ t
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d))))
    hequ heqv

end PaperFormalization.Internal

end
