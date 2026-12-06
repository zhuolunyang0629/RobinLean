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

def dongli_lipschitz_domain (d : ℕ) (M R₀ : ℝ) (Ω : dongli_O d) : Prop :=
  0 ≤ M ∧ 0 < R₀ ∧ ∀ x ∈ frontier (Ω : Set (dongli_E d)),
    ∃ Q : dongli_E d ≃ₗᵢ[ℝ] dongli_Y d,
    ∃ ψ : dongli_E (d - 1) → ℝ, LipschitzWith (Real.toNNReal M) ψ ∧
      ∀ z ∈ Metric.ball x R₀,
        (z ∈ (Ω : Set (dongli_E d)) ↔ ψ (Q (z - x)).ofLp.1 < (Q (z - x)).ofLp.2)

end PaperFormalization.Internal
end
