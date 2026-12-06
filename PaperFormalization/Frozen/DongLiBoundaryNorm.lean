module

public import PaperFormalization.Internal.DongLiCarriers
public import PaperFormalization.Frozen.DongLiSurface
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
noncomputable def dongli_boundary_norm (d : ℕ) (p : ℝ) (Ω : dongli_O d)
    (h : dongli_E d → ℝ) : ℝ≥0∞ :=
  let q := p / (p - 1)
  let σ := dongli_surface d Ω
  eLpNorm h (ENNReal.ofReal q) σ +
    (∫⁻ xy : dongli_E d × dongli_E d,
      (ENNReal.ofReal |h xy.1 - h xy.2|) ^ q /
        (ENNReal.ofReal (dist xy.1 xy.2)) ^ ((d : ℝ) - 1 + q / p)
      ∂(σ.prod σ)) ^ (1 / q)

end PaperFormalization.Internal
end
