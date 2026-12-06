module

public import PaperFormalization.Internal.DongLiCarriers
public import PaperFormalization.Frozen.WeakGradient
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

def dongli_w1p (d : ℕ) (p : ℝ) (Ω : dongli_O d)
    (u : dongli_E d → ℝ) (Du : dongli_E d → dongli_E d) : Prop :=
  MemLp u (ENNReal.ofReal p) (volume.restrict (Ω : Set (dongli_E d))) ∧
  MemLp Du (ENNReal.ofReal p) (volume.restrict (Ω : Set (dongli_E d))) ∧
  PaperFormalization.Sobolev.has_weak_gradient_on Ω u Du

end PaperFormalization.Internal
end
