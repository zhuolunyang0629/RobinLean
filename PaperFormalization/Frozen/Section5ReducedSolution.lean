module

public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Weak reduced equation

Weak form of the reduced equation of Section 5 (Proposition 5.1, Lemmas 5.2–5.4 and 5.6, Lemma 6.1,
Proposition 6.2).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Section5

def section5_is_reduced_solution {d : ℕ}
    (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (ε μ γ : ℝ) (_hε : 0 < ε) (_hμ : 0 < μ) (_hγ : 0 < γ)
    (u : ↥(Sobolev.h1_subspace B))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  LocallyIntegrableOn F (B : Set (EuclideanSpace ℝ (Fin d))) volume ∧
  LocallyIntegrableOn G (B : Set (EuclideanSpace ℝ (Fin d))) volume ∧
  ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ →
    HasCompactSupport ψ → tsupport ψ ⊆ (B : Set (EuclideanSpace ℝ (Fin d))) →
    Integrable (fun t => (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • u.val.snd t))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) ∧
    Integrable (fun t => (fderiv ℝ ψ t) (F t))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) ∧
    Integrable (fun t => (2 * γ⁻¹ * u.val.fst t) * ψ t)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) ∧
    Integrable (fun t => G t * ψ t)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (∫ t, (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • u.val.snd t - F t)
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) +
    (∫ t, (2 * γ⁻¹ * u.val.fst t + G t) * ψ t
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) = 0

end PaperFormalization.Section5

end
