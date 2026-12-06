module

public import PaperFormalization.Internal.DongLiCarriers
public import PaperFormalization.Frozen.DongLiIdentityOscillation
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

def dongli_assumption_identity (d : ℕ) (M R₀ θ : ℝ) (Ω : dongli_O d) : Prop :=
  1 ≤ M ∧ 0 < R₀ ∧ R₀ ≤ 1 ∧
  (∀ x ∈ (Ω : Set (dongli_E d)), ∀ r : ℝ, 0 < r → r ≤ R₀ →
    Metric.ball x r ⊆ (Ω : Set (dongli_E d)) →
    ∃ _Q : dongli_E d ≃ₗᵢ[ℝ] dongli_Y d, dongli_identity_oscillation d r θ) ∧
  (∀ x ∈ frontier (Ω : Set (dongli_E d)), ∀ r : ℝ, 0 < r → r ≤ R₀ →
    ∃ o : dongli_E d, ∃ Q : dongli_E d ≃ₗᵢ[ℝ] dongli_Y d,
      let y := fun z => (Q (z - o)).ofLp
      (y x).1 = 0 ∧ -(M * r) < (y x).2 ∧ (y x).2 ≤ 0 ∧
      dongli_identity_oscillation d r θ ∧
      (∀ z : dongli_E d, ‖(y z).1‖ < r → 0 < (y z).2 → (y z).2 < M * r →
        z ∈ (Ω : Set (dongli_E d))) ∧
      (∀ z : dongli_E d, ‖(y z).1‖ < r → -(2 * M * r) < (y z).2 →
        (y z).2 < -(M * r) → z ∉ (Ω : Set (dongli_E d))) ∧
      volume {z : dongli_E d | z ∈ (Ω : Set (dongli_E d)) ∧ ‖(y z).1‖ < r ∧
        -(M * r) < (y z).2 ∧ (y z).2 < 0} ≤
          ENNReal.ofReal θ * volume (Metric.ball (0 : dongli_E d) r))

end PaperFormalization.Internal
end
