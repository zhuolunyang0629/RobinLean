module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsOneLeUniformBound
public import PaperFormalization.Internal.Section5LinftyBoundAssembly

/-! # Lemma 5.3 (nonnegative s), internal: the frozen statement, proved from the I01 bound for all d ≥ 1 -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- Lemma 5.3 with nonnegative s; the type is byte-identical to the frozen
`PaperFormalization.Section5.section5_inhomogeneous_nonnegative_s`. -/
theorem section5_inhomogeneous_nonnegative_s_internal :
  ∀ (n : ℕ), 2 ≤ n → ∀ (σ s : ℝ), 0 < σ → 0 ≤ s → s ≤ 1 / 2 →
  ∃ C : ℝ, 0 < C ∧ ∀ (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ),
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  ∀ (F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (G : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace B)),
    section5_mem_h10 B u → section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u F G →
    section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < (∞ : ℝ≥0∞) →
    section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < (∞ : ℝ≥0∞) →
    eLpNorm u.val.fst ∞ (volume.restrict (Metric.ball 0 1)) ≤
      ENNReal.ofReal C * (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F +
        section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G) := by
  apply section5_inhomogeneous_nonnegative_s_of_small_eps
  intro d hd σ s hσ hs hs1
  exact (section5_linfty_i01_exists_weighted_norm_bound_one_le d hd σ hσ).imp fun C hC =>
    ⟨hC.1, fun ε γ hε hγ hε1 u F G hu0 hu hF hG =>
      hC.2 ε γ s hε hγ hε1 hs hs1 u F G hu0 hu hF hG⟩

end PaperFormalization.Internal

end
