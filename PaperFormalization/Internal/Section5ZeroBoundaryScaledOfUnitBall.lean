module

public import PaperFormalization.Internal.Section5ReducedDecayInterfaces
import PaperFormalization.Internal.Section5ReducedDilationH1
import PaperFormalization.Internal.Section5ReducedDilationSolution
import PaperFormalization.Internal.Section5WeightedScaling
import Mathlib.Tactic.Ring

/-! # Lemma 5.3 on `B_R` from Lemma 5.3 on the unit ball, by dilation

For a zero-boundary reduced solution `u` on `B_R`, `ũ = u(R ·)` is a
zero-boundary reduced solution on `B_1` with parameter `ε / R²` and forcing `R⁻¹ F(R ·)`,
`G(R ·)`; its essential supremum equals that of `u`, and both weighted norms scale by exactly
`R ^ (1 + σ - 2 s)` (`section5_weighted_rescale`). Lemma 5.3 on `B_1` (the hypothesis `h53`,
whose type is that of `section5_inhomogeneous_nonnegative_s_internal`, constant chosen before
`ε`) then gives the bound on `B_R` with the same constant.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Lemma 5.3 on `B_R` from Lemma 5.3 on `B_1` (as a hypothesis). -/
theorem section5_zero_boundary_scaled_bound_of_unit_ball
    (h53 :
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
            section5WeightedNorm ε hε (σ - 1) s (Metric.ball 0 1) G)) :
    section5_zero_boundary_scaled_bound_statement := by
  intro n hn σ s hσ hs hs1
  obtain ⟨C, hC, hbound⟩ := h53 n hn σ s hσ hs hs1
  refine ⟨C, hC, ?_⟩
  intro ε γ R hε hγ hR B F G u hu0 hsol hF hG
  have hεR : 0 < ε / R ^ 2 := div_pos hε (pow_pos hR 2)
  obtain ⟨hFs, hGs⟩ := section5_weighted_rescale (n - 1) R ε hR hε hεR σ s F G
  have h := hbound (ε / R ^ 2) γ hεR hγ (fun t => R⁻¹ • F (R • t)) (fun t => G (R • t))
    (section5DilationH1 (n - 1) R hR u)
    (section5DilationH1_mem_h10 (n - 1) R hR u hu0)
    (section5_dilation_reduced_solution (n - 1) R ε γ hR hε hγ hεR u _ F G
      (section5DilationH1_fst (n - 1) R hR u) (section5DilationH1_snd (n - 1) R hR u) hsol)
    (by rw [hFs]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF)
    (by rw [hGs]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG)
  rw [section5DilationH1_eLpNorm_top, hFs, hGs] at h
  calc _ ≤ _ := h
    _ = _ := by ring

end PaperFormalization.Internal

end
