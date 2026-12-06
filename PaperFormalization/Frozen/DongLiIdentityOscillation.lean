module

public import PaperFormalization.Internal.DongLiCarriers
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-! Literal definition from Dong–Li, J. Funct. Anal. 281 (2021) 109167; the conventions are those listed in the module docstring of `PaperFormalization/External/dongli_thm26_identity.lean`. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators
namespace PaperFormalization.Internal

noncomputable def dongli_identity_oscillation (d : ℕ) (r θ : ℝ) : Prop :=
  ∀ i j : Fin d,
    (∫ _y in Metric.ball (0 : dongli_E d) r,
      |(if i = j then (1 : ℝ) else 0) -
        (∫ _z in Metric.ball (0 : dongli_E (d - 1)) r,
          (if i = j then (1 : ℝ) else 0)) /
          (volume (Metric.ball (0 : dongli_E (d - 1)) r)).toReal|) /
      (volume (Metric.ball (0 : dongli_E d) r)).toReal ≤ θ

end PaperFormalization.Internal
end
