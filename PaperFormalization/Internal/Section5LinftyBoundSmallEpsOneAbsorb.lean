module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsOnePrimitive
public import PaperFormalization.Frozen.Section5ReducedSolution
import Mathlib.Tactic.Linarith

/-! # One-dimensional I01: OneAbsorb -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => EuclideanSpace ℝ (Fin 1)

theorem section5_linfty_i01_one_absorb_primitive
    (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ)
    (u : ↥(Sobolev.h1_subspace
      (⟨Metric.ball (0 : E) 1, Metric.isOpen_ball⟩ : TopologicalSpace.Opens E)))
    (F : E → E) (G : E → ℝ)
    (hu : section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ u F G)
    (H : E → E) (hH : Continuous H)
    (hP : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball (0 : E) 1 →
      (∫ x, fderiv ℝ ψ x (H x) ∂volume.restrict (Metric.ball 0 1)) =
        -(∫ x, G x * ψ x ∂volume.restrict (Metric.ball 0 1))) :
    section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ u (fun x => F x + H x) (fun _ => 0) := by
  refine ⟨hu.1.add (hH.locallyIntegrable.locallyIntegrableOn _), locallyIntegrableOn_zero, ?_⟩
  intro ψ hψ hc hsub
  have hsub' : tsupport ψ ⊆ Metric.ball (0 : E) 1 := hsub
  have hiH : Integrable (fun x => fderiv ℝ ψ x (H x))
      (volume.restrict (Metric.ball 0 1)) := by
    have hct : Continuous (fun x => fderiv ℝ ψ x (H x)) :=
      (hψ.continuous_fderiv (by simp)).clm_apply hH
    have hcp : HasCompactSupport (fun x => fderiv ℝ ψ x (H x)) := by
      apply (hc.fderiv ℝ).mono
      intro x hx
      by_contra hn
      have hz : fderiv ℝ ψ x = 0 := Function.notMem_support.mp hn
      exact hx (by simp only [hz, ContinuousLinearMap.zero_apply])
    exact (hct.integrable_of_hasCompactSupport hcp).restrict
  rcases hu.2.2 ψ hψ hc hsub' with ⟨hAu, hFψ, hUψ, hGψ, hid⟩
  simp only [TopologicalSpace.Opens.coe_mk] at hAu hFψ hUψ hGψ hid ⊢
  have hiFH2 : Integrable (fun x => fderiv ℝ ψ x (F x) + fderiv ℝ ψ x (H x))
      (volume.restrict (Metric.ball 0 1)) := hFψ.add hiH
  have hiFH : Integrable (fun x => fderiv ℝ ψ x (F x + H x))
      (volume.restrict (Metric.ball 0 1)) :=
    hiFH2.congr (.of_forall fun x => by simp only [map_add])
  refine ⟨hAu, hiFH, hUψ, by simp only [zero_mul]; exact integrable_zero _ _ _, ?_⟩
  simp only [map_sub, map_add, add_mul, add_zero] at hid ⊢
  rw [integral_sub hAu hFψ, integral_add hUψ hGψ] at hid
  rw [integral_sub hAu hiFH2, integral_add hFψ hiH, hP ψ hψ hc hsub']
  linarith only [hid]

end PaperFormalization.Internal

end
