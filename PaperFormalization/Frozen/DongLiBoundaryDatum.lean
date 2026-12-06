module

public import PaperFormalization.Internal.DongLiCarriers
public import PaperFormalization.Frozen.DongLiSmoothTests
public import PaperFormalization.Frozen.DongLiBoundaryNorm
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
def dongli_boundary_datum (d : ℕ) (p : ℝ) (Ω : dongli_O d) :=
  {ℓ : dongli_smooth_tests d →ₗ[ℝ] ℝ //
    (∀ ψ χ : dongli_smooth_tests d,
      Set.EqOn (ψ : dongli_E d → ℝ) (χ : dongli_E d → ℝ)
        (frontier (Ω : Set (dongli_E d))) → ℓ ψ = ℓ χ) ∧
    ∃ C : ℝ≥0, ∀ ψ : dongli_smooth_tests d,
      ENNReal.ofReal |ℓ ψ| ≤ (C : ℝ≥0∞) * dongli_boundary_norm d p Ω ψ}

end PaperFormalization.Internal
end
