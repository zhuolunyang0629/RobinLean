module

public import Mathlib.Topology.Connected.Basic
public import PaperFormalization.Frozen.Section2HhalfBoundary
public import PaperFormalization.Frozen.Section2Energy
public import PaperFormalization.Frozen.Section2Admissible
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Internal.Section2VariationalEquivalenceCore
public import PaperFormalization.Internal.Section2CoercivityOfRellich
public import PaperFormalization.Internal.RellichChain
public import PaperFormalization.Internal.RellichChainSmoothing
public import PaperFormalization.Internal.RellichChainLocalization
public import PaperFormalization.Internal.UniformSmoothing
public import PaperFormalization.Internal.InwardTranslation

/-!
# Variational equivalence and unique solvability: proof provider

Proof of the frozen theorem
`PaperFormalization.Section2.variational_equivalence_and_unique_solvability` from the core
`Internal.section2_variational_equivalence_of_r21`, the conditional minimizer theorem
`Internal.section2_exists_unique_energy_minimizer_of_r15`, and the chain of Rellich-type compactness results (with their smoothing exports) leading to it.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization Filter
open scoped Topology ContDiff NNReal
open PaperFormalization.Section2

namespace PaperFormalization.Providers

theorem variational_equivalence_and_unique_solvability_result
    (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
        ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (hΩ_domain : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hD_domain : ∀ i, IsConnected (D i : Set (EuclideanSpace ℝ (Fin n))))
    (γ : ℝ) (hγ : 0 < γ)
    (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (hφ : mem_hhalf_boundary n hn Ω hΩ_bounded hΩ_lipschitz φ) :
    (∀ u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)),
      (u ∈ admissible n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap φ ∧
        ∀ v ∈ admissible n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap φ,
          energy n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk u ≤ energy n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk v) ↔
        is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk φ u) ∧
    ∃! u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)),
      is_robin_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk φ u := by
  exact Internal.section2_variational_equivalence_of_r21 n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap hΩ_domain hD_domain γ hγ k hk φ hφ
    (Internal.section2_exists_unique_energy_minimizer_of_r15
      (fun d W => Internal.rellich_r15_of_r14 d W
        (Internal.rellich_r14_of_r11 d W
          (Internal.rellich_r11_of_r07_r09_r10b d W
            (Internal.rellich_r07_of_r03 d W (@Internal.inward_translation_local_estimate d W))
            (fun f g hf hg hfg b => Internal.uniform_smoothing_normalized_bump_error_bound f g hf hg hfg b)
            (fun ρ hρ hcρ => Internal.uniform_smoothing_convolution_regular_lipschitz ρ hρ hcρ)))))

end PaperFormalization.Providers

end
