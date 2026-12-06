module

public import PaperFormalization.Internal.Section4TraceFibreBounds
public import PaperFormalization.Internal.Section4BoundsPointwiseG1
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.NormNum

import all PaperFormalization.Internal.Section4BoundsGeometry

set_option autoImplicit false
public section
open MeasureTheory
open scoped NNReal ENNReal ContDiff BigOperators
open PaperFormalization.Section4
namespace PaperFormalization.Internal

/-- The frozen scalar error is L² whenever the two literal face traces and average are L². -/
theorem section4_assembly_memLp_g1
    {d : ℕ} {R : ℝ} (γ : ℝ) (σ : ℝ≥0) (M : Fin 2 → ℝ)
    (hM : ∀ i, 0 ≤ M i) (h : Fin 2 → section4C2Graph d R)
    (hNorm : ∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (hjet : ∀ i, (h i).val 0 = 0 ∧
      HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0)
    (tr : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (b : EuclideanSpace ℝ (Fin d) → ℝ)
    (htr : ∀ i, MemLp (tr i) 2 (volume.restrict (Metric.ball 0 R)))
    (hb : MemLp b 2 (volume.restrict (Metric.ball 0 R))) :
    MemLp (fun t => γ⁻¹ *
      (section4BoundsScale h 0 t * tr 0 t + section4BoundsScale h 1 t * tr 1 t - 2 * b t))
      2 (volume.restrict (Metric.ball 0 R)) := by
  have hs (i : Fin 2) : MemLp (section4BoundsScale h i) ∞
      (volume.restrict (Metric.ball 0 R)) := by
    have hsm : Measurable (section4BoundsScale h i) := by
      exact Real.continuous_sqrt.measurable.comp
        (measurable_const.add ((measurable_fderiv ℝ (h i).val).norm.pow_const 2))
    apply memLp_top_of_bound hsm.aestronglyMeasurable (Real.sqrt (1 + M i ^ 2))
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with t ht
    have hscale := section4_bounds_scale_facts σ M hM h hNorm hjet ht i
    rw [Real.norm_of_nonneg (le_trans (by norm_num) hscale.1)]
    exact hscale.2.1
  exact ((((hs 0).mul (htr 0)).add ((hs 1).mul (htr 1))).sub (hb.const_mul 2)).const_mul γ⁻¹

end PaperFormalization.Internal

end
