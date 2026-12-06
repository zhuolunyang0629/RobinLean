module

public import PaperFormalization.Internal.Section7MainStatementsSetup
public import PaperFormalization.Internal.Section7MainRescaleBounds
public import PaperFormalization.Internal.Section5ReducedDilationSolution
public import PaperFormalization.Internal.Section5ReducedDilationH1
public import PaperFormalization.Internal.Section5ReducedDilationMeasure

/-! # Theorem 1.2, rescaling (Section7MainRescale)

The Step-1 reduced package on `ball 0 R` gives the package on `ball 0 1` with `ε/R²`, `C(1+R)³`,
`R κ`, `R s`, `R b` and `V(R ·)`, via `section5_dilation_reduced_solution`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem t7_rescale_ae_transfer (d : ℕ) (R : ℝ) (hR : 0 < R) {P : EuclideanSpace ℝ (Fin d) → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R), P t) :
    ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1), P (R • t) := by
  have h' : ∀ᵐ x ∂(Measure.map (fun t : EuclideanSpace ℝ (Fin d) => R • t)
      (volume.restrict ((fun t : EuclideanSpace ℝ (Fin d) => R • t) ⁻¹' Metric.ball 0 R))), P x := by
    rw [section5_dilation_map_restrict d R hR]
    exact Measure.ae_smul_measure h _
  have := ((section5_dilation_measurableEmbedding d R hR).ae_map_iff).mp h'
  rwa [section5_dilation_preimage_ball d R hR] at this

theorem t7_rescale_sign (n : ℕ) (hn : 2 ≤ n) (R κ : ℝ) (hR : 0 < R)
    (b : EuclideanSpace ℝ (Fin (n - 1))) (V : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (σ : EuclideanSpace ℝ (Fin (n - 1)))
    (h : 0 ≤ (V (R • σ) + inner ℝ b (R • σ) - κ * (R • σ) (t7j1 n hn)) * (R • σ) (t7j1 n hn)) :
    0 ≤ (V (R • σ) + inner ℝ (R • b) σ - R * κ * σ (t7j1 n hn)) * σ (t7j1 n hn) := by
  have e1 : inner ℝ (R • b) σ = inner ℝ b (R • σ) := by
    rw [real_inner_smul_left, real_inner_smul_right]
  have e2 : (R • σ) (t7j1 n hn) = R * σ (t7j1 n hn) := by simp
  rw [e2] at h
  rw [e1]
  have : (V (R • σ) + inner ℝ b (R • σ) - R * κ * σ (t7j1 n hn)) * σ (t7j1 n hn) =
      R⁻¹ * ((V (R • σ) + inner ℝ b (R • σ) - κ * (R * σ (t7j1 n hn))) * (R * σ (t7j1 n hn))) := by
    field_simp
  rw [this]
  exact mul_nonneg (inv_nonneg.mpr hR.le) h

theorem t7_rescale_ball_map (d : ℕ) (R : ℝ) (hR : 0 < R) :
    Set.MapsTo (fun t : EuclideanSpace ℝ (Fin d) => R • t) (Metric.ball 0 1) (Metric.ball 0 R) := by
  intro t ht
  have : t ∈ (fun t : EuclideanSpace ℝ (Fin d) => R • t) ⁻¹' Metric.ball 0 R := by
    rw [section5_dilation_preimage_ball d R hR]; exact ht
  exact this

end PaperFormalization.Internal

end
