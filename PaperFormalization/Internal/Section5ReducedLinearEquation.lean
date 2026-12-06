module

public import PaperFormalization.Frozen.Section5ReducedSolution
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Tactic.Ring

/-! # Integral linearity lemmas for the reduced weak equation -/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev PaperFormalization.Section5
open scoped ContDiff Topology

namespace PaperFormalization.Internal

theorem section5_reduced_linear_diff_integral
    (d : ℕ) (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (ε μ : ℝ) (u v w : ↥(Sobolev.h1_subspace B))
    (F H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hsecond : w.val.snd =ᵐ[
      volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))]
      (fun t => a • u.val.snd t + b • v.val.snd t))
    (huq : Integrable (fun t => (fderiv ℝ ψ t)
      ((ε + μ * ‖t‖ ^ 2) • u.val.snd t))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))))
    (huF : Integrable (fun t => (fderiv ℝ ψ t) (F t))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))))
    (hvq : Integrable (fun t => (fderiv ℝ ψ t)
      ((ε + μ * ‖t‖ ^ 2) • v.val.snd t))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))))
    (hvH : Integrable (fun t => (fderiv ℝ ψ t) (H t))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d))))) :
    (∫ t, (fderiv ℝ ψ t)
      ((ε + μ * ‖t‖ ^ 2) • w.val.snd t - (a • F t + b • H t))
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) =
    a * (∫ t, (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • u.val.snd t - F t)
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) +
    b * (∫ t, (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • v.val.snd t - H t)
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) := by
  let dψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t z => (fderiv ℝ ψ t) z
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun t => ε + μ * ‖t‖ ^ 2
  have huDiff : Integrable (fun t => dψ t (q t • u.val.snd t - F t))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) := by
    apply (huq.sub huF).congr
    filter_upwards [] with t
    dsimp only [dψ, q]
    simp only [Pi.sub_apply, map_sub]
  have hvDiff : Integrable (fun t => dψ t (q t • v.val.snd t - H t))
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) := by
    apply (hvq.sub hvH).congr
    filter_upwards [] with t
    dsimp only [dψ, q]
    simp only [Pi.sub_apply, map_sub]
  have hdiffAE : (fun t => dψ t
      (q t • w.val.snd t - (a • F t + b • H t))) =ᵐ[
      volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))]
      (fun t => a * dψ t (q t • u.val.snd t - F t) +
        b * dψ t (q t • v.val.snd t - H t)) := by
    filter_upwards [hsecond] with t ht
    rw [ht]
    dsimp only [dψ, q]
    simp only [smul_add, smul_smul, map_sub, map_add, map_smul, smul_eq_mul]
    ring
  rw [integral_congr_ae hdiffAE,
    integral_add (huDiff.const_mul a) (hvDiff.const_mul b),
    integral_const_mul, integral_const_mul]

theorem section5_reduced_linear_robin_integral
    (d : ℕ) (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (γ : ℝ) (u v w : ↥(Sobolev.h1_subspace B))
    (G K : EuclideanSpace ℝ (Fin d) → ℝ) (a b : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hfirst : w.val.fst =ᵐ[
      volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))]
      (fun t => a * u.val.fst t + b * v.val.fst t))
    (hur : Integrable (fun t => (2 * γ⁻¹ * u.val.fst t) * ψ t)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))))
    (huG : Integrable (fun t => G t * ψ t)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))))
    (hvr : Integrable (fun t => (2 * γ⁻¹ * v.val.fst t) * ψ t)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))))
    (hvK : Integrable (fun t => K t * ψ t)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d))))) :
    (∫ t, (2 * γ⁻¹ * w.val.fst t + (a * G t + b * K t)) * ψ t
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) =
    a * (∫ t, (2 * γ⁻¹ * u.val.fst t + G t) * ψ t
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) +
    b * (∫ t, (2 * γ⁻¹ * v.val.fst t + K t) * ψ t
      ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) := by
  have huTestInt : Integrable (fun t => (2 * γ⁻¹ * u.val.fst t + G t) * ψ t)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) := by
    apply (hur.add huG).congr
    filter_upwards [] with t
    simp only [Pi.add_apply]
    ring
  have hvTestInt : Integrable (fun t => (2 * γ⁻¹ * v.val.fst t + K t) * ψ t)
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) := by
    apply (hvr.add hvK).congr
    filter_upwards [] with t
    simp only [Pi.add_apply]
    ring
  have htestAE : (fun t =>
      (2 * γ⁻¹ * w.val.fst t + (a * G t + b * K t)) * ψ t) =ᵐ[
      volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))]
      (fun t => a * ((2 * γ⁻¹ * u.val.fst t + G t) * ψ t) +
        b * ((2 * γ⁻¹ * v.val.fst t + K t) * ψ t)) := by
    filter_upwards [hfirst] with t ht
    rw [ht]
    ring
  rw [integral_congr_ae htestAE,
    integral_add (huTestInt.const_mul a) (hvTestInt.const_mul b),
    integral_const_mul, integral_const_mul]

theorem section5_reduced_linear_weighted_zero
    (a b x y z w : ℝ) (hxy : x + y = 0) (hzw : z + w = 0) :
    (a * x + b * z) + (a * y + b * w) = 0 := by
  calc
    (a * x + b * z) + (a * y + b * w) = a * (x + y) + b * (z + w) := by ring
    _ = a * 0 + b * 0 := by rw [hxy, hzw]
    _ = 0 := by ring


end PaperFormalization.Internal

end
