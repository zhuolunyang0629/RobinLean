module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsOneUniformBound
public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsTwoLeUniformBound

/-! # One-dimensional I01: OneLeUniformBound -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- Lemma 5.3, I01 regime (0 < ε ≤ 1), for every dimension d ≥ 1 (d = 1 and d ≥ 2 by cases). -/
theorem section5_linfty_i01_exists_weighted_norm_bound_one_le
    (d : ℕ) (hd : 1 ≤ d) (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε γ s : ℝ) (hε : 0 < ε) (hγ : 0 < γ),
      ε ≤ 1 → 0 ≤ s → s ≤ 1 / 2 →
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
  by_cases hdone : d = 1
  · exact section5_linfty_i01_exists_weighted_norm_bound_one d hdone σ hσ
  · exact section5_linfty_i01_exists_weighted_norm_bound_two_le d (by omega) σ hσ

end PaperFormalization.Internal

end
