module

public import PaperFormalization.Internal.DongLiCarriers
public import PaperFormalization.Frozen.DongLiBoundaryDatum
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
noncomputable def dongli_dual_norm (d : ℕ) (p : ℝ) (Ω : dongli_O d)
    (ℓ : dongli_boundary_datum d p Ω) : ℝ≥0∞ :=
  ⨆ ψ : dongli_smooth_tests d,
    ENNReal.ofReal |ℓ.val ψ| / dongli_boundary_norm d p Ω ψ

end PaperFormalization.Internal
end
