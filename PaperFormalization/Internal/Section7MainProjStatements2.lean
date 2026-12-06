module

public import PaperFormalization.Internal.Section7MainProjStatements
public import PaperFormalization.Internal.Section7MainStatementsRadial

/-! # The first-mode projection part 2: sub-contracts and the composition contract

Proof-free contracts for the remaining (part 2) steps of `t7_first_mode_statement`:
bounded strongly measurable representatives of the forcing, the sphere moments, regularity of the
first modes, and the composition `t7_proj_compose_statement` (the `A, B` bounds, Step-3 link,
Step-4 extraction, with `V₁ = W/c²`, `c² = ∫ ξ₁² dP`). Nothing here asserts any statement. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ContDiff

open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Forcing representatives. The forcing bounds of `t7_reduced_pkg` hold everywhere on `B₁` for strongly measurable
representatives (the weak equation only sees `F, G` a.e. on `B₁`). -/
def t7_proj_modify_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (ε γ C β : ℝ) (hε : 0 < ε) (hγ : 0 < γ)
    (s : EuclideanSpace ℝ (Fin (n - 1)))
    (vb : ↥(Sobolev.h1_subspace
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, Metric.isOpen_ball⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))))))
    (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (G : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    section5_is_reduced_solution ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, Metric.isOpen_ball⟩
      ε 1 γ hε zero_lt_one hγ vb F G → 0 ≤ C →
    (∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
      ‖F t‖ ≤ C * ‖t‖ * (ε + ‖t‖ ^ 2) ∧
      |G t + γ⁻¹ * inner ℝ s t| ≤ C * (ε + ‖t‖ ^ 2) + C * ‖t‖ ^ (1 + β)) →
    ∃ (F' : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
      (G' : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
      StronglyMeasurable F' ∧ StronglyMeasurable G' ∧
      section5_is_reduced_solution ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, Metric.isOpen_ball⟩
        ε 1 γ hε zero_lt_one hγ vb F' G' ∧
      ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
        ‖F' t‖ ≤ C * ‖t‖ * (ε + ‖t‖ ^ 2) ∧
        |G' t + γ⁻¹ * inner ℝ s t| ≤ C * (ε + ‖t‖ ^ 2) + C * ‖t‖ ^ (1 + β)

/-- Sphere moments of `P` (`n = 2`: the two-point measure, `c² = 1`). -/
def t7_proj_moments_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n),
    0 < ∫ ξ, ξ (t7j1 n hn) ^ 2 ∂(t7pP n hn) ∧
    (∫ ξ, ξ (t7j1 n hn) ^ 2 ∂(t7pP n hn)) ≤ 1 ∧
    (∫ ξ, ξ (t7j1 n hn) ∂(t7pP n hn)) = 0 ∧
    ∀ v : EuclideanSpace ℝ (Fin (n - 1)),
      ∫ ξ, inner ℝ v ξ * ξ (t7j1 n hn) ∂(t7pP n hn) =
        v (t7j1 n hn) * ∫ ξ, ξ (t7j1 n hn) ^ 2 ∂(t7pP n hn)

/-- Regularity of the first modes: for `V` continuous on `B₁`, `W` is continuous on `[0,1)` and
`ξ ↦ V(rξ)` is `P`-a.e.-strongly measurable (`0 < r < 1`); the modes of strongly measurable `F, G` are
a.e.-strongly measurable on `(0,1)`. -/
def t7_proj_mode_regularity_statement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n),
    (∀ V : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, ContinuousOn V (Metric.ball 0 1) →
      ContinuousOn (t7p_mode n hn V) (Set.Ico 0 1) ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, AEStronglyMeasurable (fun ξ => V (r • ξ)) (t7pP n hn)) ∧
    (∀ F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)), StronglyMeasurable F →
      AEStronglyMeasurable (t7p_modeRad n hn F) (volume.restrict (Set.Ioo 0 1)) ∧
      AEStronglyMeasurable (t7p_meanFst n hn F) (volume.restrict (Set.Ioo 0 1))) ∧
    (∀ G : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, StronglyMeasurable G →
      AEStronglyMeasurable (t7p_mode n hn G) (volume.restrict (Set.Ioo 0 1)))

/-- Composition contract: part 1 (`t7_proj_identity_statement`) and the three part-2 contracts give the first-mode projection. -/
def t7_proj_compose_statement : Prop :=
  t7_proj_identity_statement → t7_proj_modify_statement → t7_proj_moments_statement →
    t7_proj_mode_regularity_statement → t7_first_mode_statement

end PaperFormalization.Internal

end
