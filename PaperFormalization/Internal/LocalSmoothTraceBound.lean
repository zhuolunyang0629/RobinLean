module

public import PaperFormalization.Frozen.LipschitzBoundary
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PaperFormalization.Internal.CompactBoundaryChart
import PaperFormalization.Internal.GraphMeasure
import PaperFormalization.Internal.GraphSurfaceIntegral
import PaperFormalization.Internal.InteriorGraphStrip
import PaperFormalization.Internal.GraphStripRestriction
import PaperFormalization.Internal.H1PhysicalGraphStrip
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Local smooth trace bounds on Lipschitz boundaries

A compact graph patch covers the frontier near each boundary point. Its surface
integral is controlled by a positive interior graph strip and then by the bulk
function and gradient integrals. Both the neighborhood and the bound are chosen
from the boundary chart before the ambient smooth function is introduced.
-/

set_option autoImplicit false

public section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace PaperFormalization.Internal

/-- Near each frontier point of a bounded open set with Lipschitz boundary, one
positive constant controls the local surface square integral of every ambient
`C¹` real function by its bulk function and gradient square integrals. -/
theorem exists_pos_local_integral_sq_frontier_le_bulk
    {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hbounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hboundary : PaperFormalization.Geometry.has_lipschitz_boundary Ω)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ F : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 F →
        (∫ z in frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x ρ,
          (F z) ^ 2 ∂(euclideanHausdorffMeasure (n - 1) :
            Measure (EuclideanSpace ℝ (Fin n)))) ≤
        C * ((∫ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), (F z) ^ 2 ∂volume) +
          (∫ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient F z‖ ^ 2 ∂volume)) := by
  obtain ⟨r, hr, Q, φ, hφ0, K, hφ, hchart⟩ := hboundary x hx
  obtain ⟨ρ, hρ, hρr, hheight, hpatch, _, hcover⟩ :=
    exists_compact_boundary_graph_patch x Q hr hφ0 hφ hchart
  let s : Set (EuclideanSpace ℝ (Fin (n - 1))) := Metric.closedBall 0 ρ
  let g : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ x + Q.symm (WithLp.toLp 2 (y, φ y))
  have hs : IsCompact s := isCompact_closedBall 0 ρ
  have hsub : s ⊆ Metric.ball 0 r := by
    intro y hy
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hρr)
  have hφs : LipschitzOnWith K φ s := hφ.mono hsub
  have hy : ∀ y ∈ s, ‖y‖ < r := fun y hy ↦ mem_ball_zero_iff.mp (hsub hy)
  obtain ⟨a, ha, hstrip⟩ := exists_pos_orthonormal_graph_strip_subset x Q hs
    hφs.continuousOn hy hheight hchart
  let Ψ : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ x + Q.symm (WithLp.toLp 2 (p.1, φ p.1 + p.2))
  let S := Ψ '' (s ×ˢ Set.Icc (0 : ℝ) a)
  let L : ℝ≥0 := (2 : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal * max 1 K
  let k : ℝ := (L : ℝ) ^ (n - 1)
  let C : ℝ := k * (2 + a ^ 2) / a + 1
  have hk : 0 ≤ k := pow_nonneg L.coe_nonneg _
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    (div_nonneg (mul_nonneg hk (add_nonneg (by norm_num) (sq_nonneg a))) ha.le)
    zero_lt_one
  have hmeasure : (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict S ≤
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    volume_restrict_orthonormal_graph_strip_le x Q hs.measurableSet hφs.continuousOn a hstrip
  have hgraph_finite :
      (euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n)))
        (g '' s) < ⊤ :=
    euclideanHausdorffMeasure_graph_image_lt_top_of_isBounded (n - 1) x Q hφs hs.isBounded
  refine ⟨ρ, hρ, C, hC, ?_⟩
  intro F hF
  have hclosure : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hbounded.isCompact_closure
  have hgradient : Continuous (gradient F) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hF.continuous_fderiv one_ne_zero)
  have hbulkF : IntegrableOn (fun z ↦ (F z) ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
    (ContinuousOn.integrableOn_compact hclosure
      (hF.continuous.pow 2).continuousOn).mono_set subset_closure
  have hbulkGradient : IntegrableOn (fun z ↦ ‖gradient F z‖ ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
    (ContinuousOn.integrableOn_compact hclosure
      (hgradient.norm.pow 2).continuousOn).mono_set subset_closure
  have hgraph_integrable : IntegrableOn (fun z ↦ (F z) ^ 2) (g '' s)
      (euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))) :=
    (hF.continuous.pow 2).continuousOn.integrableOn_of_subset_isCompact hpatch
      hpatch.measurableSet Set.Subset.rfl hgraph_finite.ne
  have hlocal :
      (∫ z in frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x ρ,
        (F z) ^ 2 ∂(euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n)))) ≤
      ∫ z in g '' s, (F z) ^ 2 ∂(euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))) :=
    integral_mono_measure (Measure.restrict_mono_set _ hcover)
      (Filter.Eventually.of_forall fun z ↦ sq_nonneg (F z)) hgraph_integrable
  let T : ℝ := ∫ y in s, (F (g y)) ^ 2 ∂volume
  let U : ℝ := ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), (F z) ^ 2 ∂volume
  let V : ℝ := ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient F z‖ ^ 2 ∂volume
  have hsurface :
      (∫ z in g '' s, (F z) ^ 2 ∂(euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n)))) ≤ k * T :=
    integral_sq_graph_image_le_volume (n - 1) x Q hφs hs hF.continuous
  have hstripF : (∫ z in S, (F z) ^ 2 ∂volume) ≤ U :=
    integral_mono_measure hmeasure
      (Filter.Eventually.of_forall fun z ↦ sq_nonneg (F z)) hbulkF
  have hstripGradient : (∫ z in S, ‖gradient F z‖ ^ 2 ∂volume) ≤ V :=
    integral_mono_measure hmeasure
      (Filter.Eventually.of_forall fun z ↦ sq_nonneg ‖gradient F z‖) hbulkGradient
  have hphysical : a * T ≤ 2 * (∫ z in S, (F z) ^ 2 ∂volume) +
      a ^ 2 * (∫ z in S, ‖gradient F z‖ ^ 2 ∂volume) :=
    mul_integral_sq_physical_graph_boundary_le_bulk_gradient x Q hF hs hφs.continuousOn ha
  have hbound : a * T ≤ 2 * U + a ^ 2 * V := hphysical.trans
    (add_le_add (mul_le_mul_of_nonneg_left hstripF (by norm_num))
      (mul_le_mul_of_nonneg_left hstripGradient (sq_nonneg a)))
  have hT : T ≤ (2 * U + a ^ 2 * V) / a := (le_div_iff₀ ha).mpr
    ((mul_comm T a).le.trans hbound)
  have hU : 0 ≤ U := integral_nonneg fun z ↦ sq_nonneg (F z)
  have hV : 0 ≤ V := integral_nonneg fun z ↦ sq_nonneg ‖gradient F z‖
  have henergy : 2 * U + a ^ 2 * V ≤ (2 + a ^ 2) * (U + V) := by
    calc
      2 * U + a ^ 2 * V ≤ (2 * U + a ^ 2 * V) + (a ^ 2 * U + 2 * V) :=
        le_add_of_nonneg_right (add_nonneg (mul_nonneg (sq_nonneg a) hU)
          (mul_nonneg (by norm_num) hV))
      _ = (2 + a ^ 2) * (U + V) := by ring
  calc
    (∫ z in frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x ρ,
        (F z) ^ 2 ∂(euclideanHausdorffMeasure (n - 1) :
          Measure (EuclideanSpace ℝ (Fin n)))) ≤ k * T := hlocal.trans hsurface
    _ ≤ k * ((2 * U + a ^ 2 * V) / a) := mul_le_mul_of_nonneg_left hT hk
    _ = (k / a) * (2 * U + a ^ 2 * V) := by ring
    _ ≤ (k / a) * ((2 + a ^ 2) * (U + V)) :=
      mul_le_mul_of_nonneg_left henergy (div_nonneg hk ha.le)
    _ = (C - 1) * (U + V) := by dsimp only [C]; ring
    _ ≤ C * (U + V) :=
      mul_le_mul_of_nonneg_right (sub_le_self C zero_le_one) (add_nonneg hU hV)

end PaperFormalization.Internal

end
