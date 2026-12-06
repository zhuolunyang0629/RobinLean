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
def dongli_weak_identity (d : ℕ) (p : ℝ) (Ω : dongli_O d)
    (f : Fin d → dongli_E d → ℝ) (g : dongli_E d → ℝ)
    (ℓ : dongli_boundary_datum d p Ω) (Du : dongli_E d → dongli_E d) : Prop :=
  ∀ ψ : dongli_smooth_tests d,
    -(∫ x in (Ω : Set (dongli_E d)), (fderiv ℝ (ψ : dongli_E d → ℝ) x) (Du x)) =
      -(∫ x in (Ω : Set (dongli_E d)), ∑ i : Fin d,
        f i x * (fderiv ℝ (ψ : dongli_E d → ℝ) x) (PiLp.single 2 i (1 : ℝ))) +
      (∫ x in (Ω : Set (dongli_E d)), g x * (ψ : dongli_E d → ℝ) x) - ℓ.val ψ

end PaperFormalization.Internal
end
