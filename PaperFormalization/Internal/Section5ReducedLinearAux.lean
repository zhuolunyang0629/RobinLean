module

public import PaperFormalization.Frozen.Section5ReducedSolution
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Tactic.Ring

/-! # Auxiliary lemmas for linearity of the reduced weak equation -/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev PaperFormalization.Section5
open scoped ContDiff Topology

namespace PaperFormalization.Internal

theorem section5_reduced_linear_first_coordinate
    (d : ℕ) (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (u v : ↥(Sobolev.h1_subspace B)) (a b : ℝ) :
    (a • u + b • v).val.fst =ᵐ[
      volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))]
      (fun t => a * u.val.fst t + b * v.val.fst t) := by
  change ((a • u.val + b • v.val).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
    volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))] _
  rw [WithLp.add_fst, WithLp.smul_fst, WithLp.smul_fst]
  filter_upwards [Lp.coeFn_add (a • u.val.fst) (b • v.val.fst),
    Lp.coeFn_smul a u.val.fst, Lp.coeFn_smul b v.val.fst] with t hadd hsmula hsmulb
  simp only [Pi.add_apply] at hadd
  rw [hsmula, hsmulb] at hadd
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hadd

theorem section5_reduced_linear_second_coordinate
    (d : ℕ) (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (u v : ↥(Sobolev.h1_subspace B)) (a b : ℝ) :
    (a • u + b • v).val.snd =ᵐ[
      volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))]
      (fun t => a • u.val.snd t + b • v.val.snd t) := by
  change ((a • u.val + b • v.val).snd : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)) =ᵐ[
    volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))] _
  rw [WithLp.add_snd, WithLp.smul_snd, WithLp.smul_snd]
  filter_upwards [Lp.coeFn_add (a • u.val.snd) (b • v.val.snd),
    Lp.coeFn_smul a u.val.snd, Lp.coeFn_smul b v.val.snd] with t hadd hsmula hsmulb
  simp only [Pi.add_apply] at hadd
  rw [hsmula, hsmulb] at hadd
  simpa only [Pi.add_apply, Pi.smul_apply] using hadd

theorem section5_reduced_linear_test_integrability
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
    (hvq : Integrable (fun t => (fderiv ℝ ψ t)
      ((ε + μ * ‖t‖ ^ 2) • v.val.snd t))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))))
    (hvH : Integrable (fun t => (fderiv ℝ ψ t) (H t))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))))
    (hvr : Integrable (fun t => (2 * γ⁻¹ * v.val.fst t) * ψ t)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))))
    (hvK : Integrable (fun t => K t * ψ t)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun t => (fderiv ℝ ψ t)
      ((ε + μ * ‖t‖ ^ 2) • w.val.snd t))
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) ∧
    Integrable (fun t => (fderiv ℝ ψ t) (a • F t + b • H t))
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) ∧
    Integrable (fun t => (2 * γ⁻¹ * w.val.fst t) * ψ t)
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) ∧
    Integrable (fun t => (a * G t + b * K t) * ψ t)
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) := by
  let dψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t z => (fderiv ℝ ψ t) z
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun t => ε + μ * ‖t‖ ^ 2
  have hqAE : (fun t => dψ t (q t • w.val.snd t)) =ᵐ[
      volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))]
      (fun t => a * dψ t (q t • u.val.snd t) + b * dψ t (q t • v.val.snd t)) := by
    filter_upwards [hsecond] with t ht
    rw [ht]
    dsimp only [dψ]
    simp only [smul_add, smul_smul, map_add, map_smul, smul_eq_mul]
    ring
  have hFAE : (fun t => dψ t (a • F t + b • H t)) =ᵐ[
      volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))]
      (fun t => a * dψ t (F t) + b * dψ t (H t)) := by
    filter_upwards [] with t
    dsimp only [dψ]
    simp only [map_add, map_smul, smul_eq_mul]
  have hrobinAE : (fun t => (2 * γ⁻¹ * w.val.fst t) * ψ t) =ᵐ[
      volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))]
      (fun t => a * ((2 * γ⁻¹ * u.val.fst t) * ψ t) +
        b * ((2 * γ⁻¹ * v.val.fst t) * ψ t)) := by
    filter_upwards [hfirst] with t ht
    rw [ht]
    ring
  have hforcingAE : (fun t => (a * G t + b * K t) * ψ t) =ᵐ[
      volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))]
      (fun t => a * (G t * ψ t) + b * (K t * ψ t)) := by
    filter_upwards [] with t
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((huq.const_mul a).add (hvq.const_mul b)).congr hqAE.symm
  · exact ((huF.const_mul a).add (hvH.const_mul b)).congr hFAE.symm
  · exact ((hur.const_mul a).add (hvr.const_mul b)).congr hrobinAE.symm
  · exact ((huG.const_mul a).add (hvK.const_mul b)).congr hforcingAE.symm


end PaperFormalization.Internal

end
