module

public import PaperFormalization.Internal.Section5LinftyBoundLargeEpsUniformBound
public import PaperFormalization.Internal.Section5LinftyBoundLargeEpsPlaneUniformBound

/-! # The uniform I02 bound in all dimensions at least two -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The I02 bound in every dimension at least two, with a constant chosen before
ε and γ (in fact before s as well). -/
theorem section5_linfty_i02_exists_weighted_norm_bound_of_two_le
    (d : ℕ) (hd : 2 ≤ d) (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε γ s : ℝ) (hε : 0 < ε) (hγ : 0 < γ),
      1 ≤ ε → 0 ≤ s →
      ∀ (u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
        (F : E d → E d) (G : E d → ℝ),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
        ε 1 γ hε zero_lt_one hγ u F G →
      section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤ →
      section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤ →
      eLpNorm u.val.fst ∞ (volume.restrict (Metric.ball 0 1)) ≤
        ENNReal.ofReal C * (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F +
          section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G) := by
  by_cases hplane : d = 2
  · subst d
    exact section5_linfty_i02_plane_exists_weighted_norm_bound σ hσ
  · exact section5_linfty_i02_exists_weighted_norm_bound d (by omega) σ hσ

end PaperFormalization.Internal

end
