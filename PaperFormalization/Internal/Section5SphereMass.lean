module

public import PaperFormalization.Frozen.Section5SphereProbability
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import PaperFormalization.Internal.Section5SphereMassCharts

/-! # Mass and normalization of Section 5 sphere measure -/

set_option autoImplicit false

public section

open MeasureTheory Metric Module
open scoped NNReal ENNReal Pointwise

namespace PaperFormalization.Internal

/-- The actual Hausdorff sphere mass is positive and finite, and the frozen
normalization has total mass one. -/
theorem section5_sphere_mass (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R) :
    let H : Measure (EuclideanSpace ℝ (Fin d)) := Measure.euclideanHausdorffMeasure (d - 1)
    0 < H (Metric.sphere 0 R) ∧ H (Metric.sphere 0 R) < ⊤ ∧
      PaperFormalization.Section5.section5SphereProbability d hd R hR Set.univ = 1 := by
  let H : Measure (EuclideanSpace ℝ (Fin d)) := Measure.euclideanHausdorffMeasure (d - 1)
  change 0 < H (Metric.sphere 0 R) ∧ H (Metric.sphere 0 R) < ⊤ ∧ _
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1) :=
    ⟨by simp only [finrank_euclideanSpace, Fintype.card_fin]; omega⟩
  let v : EuclideanSpace ℝ (Fin d) := PiLp.single 2 ⟨0, hd⟩ (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  have hpos1 : 0 < H (sphere 0 1) := section5_unit_sphere_mass_pos (d - 1) v hv
  have hfin1 : H (sphere 0 1) < ⊤ := section5_unit_sphere_mass_lt_top (d - 1)
  have hscale : H (sphere 0 R) = (‖R‖₊ : ℝ≥0∞) ^ (d - 1) * H (sphere 0 1) := by
    have hs : R • sphere (0 : EuclideanSpace ℝ (Fin d)) 1 = sphere 0 R := by
      rw [smul_sphere' hR.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hR, mul_one]
    simpa only [hs, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow] using
      Measure.euclideanHausdorffMeasure_smul₀ (d - 1) hR.ne' (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hpos : 0 < H (sphere 0 R) := by
    rw [hscale]
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.pow_pos (by simp [hR.ne']) _, hpos1⟩
  have hfin : H (sphere 0 R) < ⊤ := by
    rw [hscale]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hfin1
  refine ⟨hpos, hfin, ?_⟩
  simp only [PaperFormalization.Section5.section5SphereProbability, Measure.smul_apply,
    Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hpos.ne' hfin.ne


end PaperFormalization.Internal

end
