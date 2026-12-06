module

public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Internal.Section4FlatteningDeterminants

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- P1. Regularity, derivative and Jacobian of the Section 4 flattening map for graphs that
satisfy only the frozen Section 3 geometry (C¹ with Lipschitz derivative). -/
def section3_flattening_c1_statement : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (ε R c₁ c₂ : ℝ), 0 < ε → 0 < R → 0 < c₁ → 0 < c₂ →
  ∀ (h₀ h₁ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair h₀ h₁) →
  ∀ (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)),
    ContDiffOn ℝ 1 (section4FlatteningMap ε h₀ h₁ a Q) (section4FlatteningY Q ε R) ∧
    ContDiffOn ℝ 1 (section4FlatteningInv ε h₀ h₁ a Q)
      (section4FlatteningW a Q ε R h₀ h₁) ∧
    (∀ y ∈ section4FlatteningY Q ε R,
      fderiv ℝ (section4FlatteningMap ε h₀ h₁ a Q) y =
        section4FlatteningMapDerivative ε h₀ h₁ Q y) ∧
    (∀ x ∈ section4FlatteningW a Q ε R h₀ h₁,
      fderiv ℝ (section4FlatteningInv ε h₀ h₁ a Q) x =
        section4FlatteningInvDerivative ε h₀ h₁ a Q x) ∧
    (∀ y ∈ section4FlatteningY Q ε R,
      LinearMap.det (fderiv ℝ (section4FlatteningMap ε h₀ h₁ a Q) y).toLinearMap =
        section4FlatteningDelta ε h₀ h₁ (Q y).fst / (2 * ε)) ∧
    (∀ x ∈ section4FlatteningW a Q ε R h₀ h₁,
      LinearMap.det (fderiv ℝ (section4FlatteningInv ε h₀ h₁ a Q) x).toLinearMap =
        2 * ε / section4FlatteningDelta ε h₀ h₁ ((Q (x - a)).fst)) ∧
    (∀ y ∈ section4FlatteningY Q ε R,
      ‖fderiv ℝ (section4FlatteningMap ε h₀ h₁ a Q) y‖ ≤
        2 * (1 + 3 * c₂ + (ε + 2 * c₂ * R ^ 2) / (2 * ε))) ∧
    (∀ x ∈ section4FlatteningW a Q ε R h₀ h₁,
      ‖fderiv ℝ (section4FlatteningInv ε h₀ h₁ a Q) x‖ ≤ 4 * (1 + 3 * c₂))

end PaperFormalization.Internal

end
