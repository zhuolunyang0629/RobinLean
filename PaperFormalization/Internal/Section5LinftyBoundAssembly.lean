module

public import PaperFormalization.Internal.Section5LinftyBoundLargeEpsUniformBoundOneLe
import Mathlib.Tactic.Positivity

/-! # Assemble the small- and large-ε bounds for Lemma 5.3 -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

theorem section5_inhomogeneous_nonnegative_s_of_small_eps
    (hI01 : ∀ (d : ℕ), 1 ≤ d → ∀ (σ s : ℝ), 0 < σ → 0 ≤ s → s ≤ 1 / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ),
        ε ≤ 1 →
        ∀ (u : ↥(Sobolev.h1_subspace
          (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)))
          (F : E d → E d) (G : E d → ℝ),
          section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
          section5_is_reduced_solution ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
            ε 1 γ hε zero_lt_one hγ u F G →
          section5WeightedNorm ε hε σ s (Metric.ball 0 1) F < ⊤ →
          section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G < ⊤ →
          eLpNorm u.val.fst ∞ (volume.restrict (Metric.ball 0 1)) ≤
            ENNReal.ofReal C * (section5WeightedNorm ε hε σ s (Metric.ball 0 1) F +
              section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G)) :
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
  intro n hn σ s hσ hs hs_le
  let d : ℕ := n - 1
  have hd : 1 ≤ d := by dsimp [d]; omega
  obtain ⟨Csmall, hCsmall, hsmall⟩ := hI01 d hd σ s hσ hs hs_le
  obtain ⟨Clarge, hClarge, hlarge⟩ :=
    section5_linfty_i02_exists_weighted_norm_bound_of_one_le d hd σ hσ
  refine ⟨max Csmall Clarge, lt_of_lt_of_le hCsmall (le_max_left _ _), ?_⟩
  intro ε γ hε hγ B F G solution hH10 hsolution hFfinite hGfinite
  by_cases hεsmall : ε ≤ 1
  · have hbound := hsmall ε γ hε hγ hεsmall solution F G hH10 hsolution hFfinite hGfinite
    exact le_trans hbound (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (le_max_left Csmall Clarge)) (by positivity))
  · have hεlarge : 1 ≤ ε := (not_le.mp hεsmall).le
    have hbound := hlarge ε γ s hε hγ hεlarge hs solution F G hH10 hsolution hFfinite hGfinite
    exact le_trans hbound (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (le_max_right Csmall Clarge)) (by positivity))

end PaperFormalization.Internal

end
