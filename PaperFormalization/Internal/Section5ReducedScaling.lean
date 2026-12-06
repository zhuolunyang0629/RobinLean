module

public import PaperFormalization.Frozen.Section5ReducedSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Division by μ in the Section 5 reduced equation

All four tested integrability clauses, local integrability of both forcings, and
the weak identity transfer through multiplication by the same nonzero scalar.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))

/-- Divide the reduced equation and both forcing terms by μ, replacing γ by μγ. -/
theorem section5_reduced_mu_division : ∀ (d : ℕ) (B : O d) (ε μ γ : ℝ)
    (hε : 0 < ε) (hμ : 0 < μ) (hγ : 0 < γ)
    (hεμ : 0 < ε / μ) (hμγ : 0 < μ * γ)
    (u : ↥(Sobolev.h1_subspace B)) (F : E d → E d) (G : E d → ℝ),
  section5_is_reduced_solution B ε μ γ hε hμ hγ u F G ↔
    section5_is_reduced_solution B (ε / μ) 1 (μ * γ) hεμ zero_lt_one hμγ u
      (fun t => μ⁻¹ • F t) (fun t => μ⁻¹ * G t) := by
  intro d B ε μ γ hε hμ hγ hεμ hμγ u F G
  have hμ0 : μ ≠ 0 := ne_of_gt hμ
  have hi : μ⁻¹ ≠ 0 := inv_ne_zero hμ0
  have ha (t : E d) : ε / μ + 1 * ‖t‖ ^ 2 = μ⁻¹ * (ε + μ * ‖t‖ ^ 2) := by
    field_simp
  have hb : 2 * (μ * γ)⁻¹ = μ⁻¹ * (2 * γ⁻¹) := by
    rw [mul_inv_rev]; ring
  have hA (ψ : E d → ℝ) :
      (fun t => (fderiv ℝ ψ t) ((ε / μ + 1 * ‖t‖ ^ 2) • u.val.snd t)) =
      μ⁻¹ • (fun t => (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • u.val.snd t)) := by
    funext t
    simp only [ha, mul_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  have hF (ψ : E d → ℝ) :
      (fun t => (fderiv ℝ ψ t) (μ⁻¹ • F t)) =
      μ⁻¹ • (fun t => (fderiv ℝ ψ t) (F t)) := by
    funext t
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  have hU (ψ : E d → ℝ) :
      (fun t => (2 * (μ * γ)⁻¹ * u.val.fst t) * ψ t) =
      μ⁻¹ • (fun t => (2 * γ⁻¹ * u.val.fst t) * ψ t) := by
    funext t
    simp only [hb, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hG (ψ : E d → ℝ) :
      (fun t => (μ⁻¹ * G t) * ψ t) = μ⁻¹ • (fun t => G t * ψ t) := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hAF (ψ : E d → ℝ) :
      (fun t => (fderiv ℝ ψ t) ((ε / μ + 1 * ‖t‖ ^ 2) • u.val.snd t - μ⁻¹ • F t)) =
      μ⁻¹ • (fun t => (fderiv ℝ ψ t) ((ε + μ * ‖t‖ ^ 2) • u.val.snd t - F t)) := by
    funext t
    simp only [ha, mul_smul, ← smul_sub, map_smul, Pi.smul_apply, smul_eq_mul]
  have hUG (ψ : E d → ℝ) :
      (fun t => (2 * (μ * γ)⁻¹ * u.val.fst t + μ⁻¹ * G t) * ψ t) =
      μ⁻¹ • (fun t => (2 * γ⁻¹ * u.val.fst t + G t) * ψ t) := by
    funext t
    simp only [hb, Pi.smul_apply, smul_eq_mul]
    ring
  unfold section5_is_reduced_solution
  simp only [show (fun t => μ⁻¹ • F t) = μ⁻¹ • F from rfl,
    show (fun t => μ⁻¹ * G t) = μ⁻¹ • G from rfl,
    locallyIntegrableOn_smul_iff, hi, false_or]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro ψ
  simp only [hA, hF, hU, hG, integrable_smul_iff hi, hAF, hUG]
  simp only [Pi.smul_def, smul_eq_mul, integral_const_mul, ← mul_add, mul_eq_zero, hi, false_or]

end PaperFormalization.Internal

end
