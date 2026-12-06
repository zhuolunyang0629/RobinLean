module

public import PaperFormalization.Internal.Section8StepWGBounds
public import PaperFormalization.Internal.Section5MainStepWAe
public import PaperFormalization.Frozen.Section5ReducedSolution

/-! # STEPW-G (Section 8): forcing bookkeeping

Rewriting the forcing of a reduced solution along function equalities, and the `L²` membership and
`(σ' − 1, s)` weighted norm of `μ⁻¹ G̃₁ + Rm` from the STEP-W bound of `μ⁻¹ G̃₁` and a remainder
bound `|Rm| ≤ A ‖t‖^{1+σ'−2s}` (via `‖t‖^{1+σ'−2s} ≤ ‖t‖^{σ'−1} (ε/μ + ‖t‖²)^{1−s}`). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Rewriting the forcing of a reduced solution along equalities of functions. -/
theorem section8_stepwg_reduced_congr {d : ℕ}
    {B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {ε μ γ : ℝ} {hε : 0 < ε} {hμ : 0 < μ} {hγ : 0 < γ} {u : ↥(Sobolev.h1_subspace B)}
    {F F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G G' : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : F = F') (hG : G = G') (h : section5_is_reduced_solution B ε μ γ hε hμ hγ u F G) :
    section5_is_reduced_solution B ε μ γ hε hμ hγ u F' G' := hF ▸ hG ▸ h

/-- `L²` membership and the `(σ' − 1, s)` weighted norm of `μ⁻¹ G̃₁ + Rm`. -/
theorem section8_stepwg_G_bounds {d : ℕ} {R₀ μ ε σ' s B₀ B₁ A : ℝ} (hR₀ : 0 < R₀) (hμ : 0 < μ)
    (hε : 0 < ε) (hσ'0 : 0 < σ') (hs1 : s ≤ 1 / 2) (hA : 0 ≤ A)
    (G₁ Rm : EuclideanSpace ℝ (Fin d) → ℝ)
    (hGae : AEStronglyMeasurable (fun t => μ⁻¹ * G₁ t + Rm t)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀)))
    (hG₁ : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀)), ‖t‖ < R₀ / 2 →
      (t ≠ 0 → ‖μ⁻¹ * G₁ t‖ / (‖t‖ ^ (σ' - 1) * (ε / μ + ‖t‖ ^ 2) ^ (1 - s)) ≤ B₀) ∧
        |G₁ t| ≤ B₁)
    (hRm : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀)), ‖t‖ < R₀ / 2 →
      |Rm t| ≤ A * ‖t‖ ^ (1 + σ' - 2 * s)) :
    MemLp (fun t => μ⁻¹ * G₁ t + Rm t) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R₀ / 2))) ∧
    section5WeightedNorm (ε / μ) (div_pos hε hμ) (σ' - 1) s
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R₀ / 2)) (fun t => μ⁻¹ * G₁ t + Rm t) ≤
      ENNReal.ofReal (B₀ + A) := by
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R₀ / 2) ⊆ Metric.ball 0 R₀ :=
    Metric.ball_subset_ball (by linarith)
  have hexp : 0 < 1 + σ' - 2 * s := by linarith
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R₀ / 2))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hmono : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R₀ / 2)) ≤
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀) :=
    Measure.restrict_mono hsub le_rfl
  have hball : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R₀ / 2))),
      ‖t‖ < R₀ / 2 := by
    filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin d)))
      (ε := R₀ / 2))] with t ht
    simpa using ht
  refine ⟨MemLp.of_bound (hGae.mono_measure hmono) (μ⁻¹ * B₁ + A * R₀ ^ (1 + σ' - 2 * s)) ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hG₁,
      ae_restrict_of_ae_restrict_of_subset hsub hRm, hball] with t ht hr htR
    have h1 : |μ⁻¹ * G₁ t| ≤ μ⁻¹ * B₁ := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hμ)]
      exact mul_le_mul_of_nonneg_left (ht htR).2 (inv_pos.2 hμ).le
    have h2 : A * ‖t‖ ^ (1 + σ' - 2 * s) ≤ A * R₀ ^ (1 + σ' - 2 * s) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (by linarith) hexp.le) hA
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    linarith [hr htR]
  · refine section5_stepw_weightedNorm_le R₀ (ε / μ) (σ' - 1) s (B₀ + A) hR₀ (div_pos hε hμ) _
      hGae ?_
    filter_upwards [hG₁, hRm] with t ht hr htR ht0
    have hpos : 0 < ‖t‖ := norm_pos_iff.2 ht0
    have hW0 : 0 < ‖t‖ ^ (σ' - 1) * (ε / μ + ‖t‖ ^ 2) ^ (1 - s) := by positivity
    have h1 := (ht htR).1 ht0
    rw [div_le_iff₀ hW0] at h1 ⊢
    have h2 := (hr htR).trans (mul_le_mul_of_nonneg_left
      (section8_stepwg_weight_lower hpos (div_pos hε hμ).le (by linarith : s ≤ 1)) hA)
    rw [Real.norm_eq_abs] at h1 ⊢
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))

end PaperFormalization.Internal

end
