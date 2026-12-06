module

public import PaperFormalization.Internal.Section5L56Statements2
public import PaperFormalization.Internal.Section5L56Statements3
public import PaperFormalization.Internal.Section5L56Statements5
public import PaperFormalization.Internal.Section5L56LocalCongr
public import PaperFormalization.Internal.Section5UHStatementsA3B
public import PaperFormalization.Internal.Section5UHDimensionalReductionExplicit
public import PaperFormalization.Internal.Section5UHStatementsG1
public import PaperFormalization.Internal.Section5UHGlobalLocal
public import PaperFormalization.Internal.Section5AffineBridge
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Lemma 5.6: the local package

`section5_l56_local_package_of` proves `section5_l56_local_package_of_statement` (the local package from the congruence of the local Robin predicate) and
`section5_l56_local_package` proves `section5_l56_local_package_statement`: the gap chart `W` of the
explicit dimensional reduction, the global-to-local restriction, the affine subtraction and the
congruence of the local Robin predicate give `w = u₊ − ℓ` solving the local Robin problem with the literal
corrected datum `gNew`, and the Section 4 block for `(gNew, w)` with constant `section4BoundsConstant γ M`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The local package, from the congruence of the local Robin predicate. -/
theorem section5_l56_local_package_of : section5_l56_local_package_of_statement := by
  intro hL1 n hn γ hγ M hM R₀ hR₀ σ hσ hσ_lt ε hε μ c₁ c₂ hμ hc₁ hc₂ h hgraphs hnorms a Q Ω D
    hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap_value k hk φ u hsol hgap_chart
    hfacesD vM hvMc hvMae g hgface A bₙ b gNew
  have hA3 := section5_dimensional_reduction_explicit n hn γ hγ M hM R₀ hR₀ σ hσ hσ_lt ε hε μ c₁ c₂
    hμ hc₁ hc₂ h hgraphs hnorms a Q
  obtain ⟨W, hb, hl, hW, hS4⟩ := hA3
  have hcont : ∀ i, ContinuousOn ((fun i => (h i).val) i)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀) :=
    fun i => (hgraphs.1 i).2.2.continuousOn
  have hG1 := section5_global_to_local_robin n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance ⟨ε, hε, hgap_value⟩ γ hγ k hk φ u hsol ε R₀ a Q (fun i => (h i).val) hε
    hR₀ hcont hgap_chart hfacesD W hb hl hW vM hvMc hvMae
  obtain ⟨w₀, hw₀, hloc₀⟩ := hG1
  have hN05 := section5_affine_local_bridge n hn ε γ R₀ c₁ c₂ hε hγ hR₀ hc₁ hc₂ h hgraphs a Q W hb
    hl hW _ w₀ hloc₀ A bₙ b
  obtain ⟨w, gNew', hwae, hgNew', hloc'⟩ := hN05
  have hloc : Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R₀ γ
      (fun i => (h i).val) gNew w := by
    refine hL1 n hn W hb hl a Q ε R₀ γ (fun i => (h i).val) gNew' gNew w (fun i t ht => ?_) hloc'
    rw [hgNew' i t ht]
    simp only [gNew, hgface i t ht]
  refine ⟨W, hb, hl, hW, w, ?_, hloc, hS4 gNew w hloc⟩
  filter_upwards [hwae, hw₀] with x h1 h2
  rw [h1, h2]

/-- The local package. -/
theorem section5_l56_local_package : section5_l56_local_package_statement :=
  section5_l56_local_package_of section5_l56_local_robin_congr

end PaperFormalization.Internal

end
