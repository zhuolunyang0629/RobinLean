module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Average
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
import PaperFormalization.Internal.Section5HomogeneousRepOfGT811
import PaperFormalization.Internal.Section5ZeroModeOfGT811Smooth

/-!
# Lemma 5.4 (zero-mode decay), conditional on the GT Corollary 8.11 proposition

The GT 8.11 proposition enters only as the premise `hGT811`; the statement after the
premise is the frozen `PaperFormalization.Section5.section5_zero_mode` proposition
(`PaperFormalization/Frozen/Section5ZeroModeDecay.lean`).

Proof: `section5_homogeneous_smooth_representative_of_gt811`
(at `d = n - 1`) supplies a smooth representative `v`; `section5_zero_mode_of_smooth_representative` gives the decay estimate for that same `v`.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Lemma 5.4 from the GT 8.11 proposition: the exact frozen statement. -/
theorem section5_zero_mode_decay_of_gt811 (hGT811 : section5_a01_gt811_smooth_statement) :
  ∀ (n : ℕ), 2 ≤ n → ∀ (R₀ ε γ : ℝ), 0 < R₀ → ∀ (hε : 0 < ε) (hγ : 0 < γ),
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩
  ∀ u : ↥(Sobolev.h1_subspace B),
  section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u (fun _ => 0) (fun _ => 0) →
  ∃ v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
    ContDiffOn ℝ ∞ v (Metric.ball 0 R₀) ∧
    v =ᵐ[volume.restrict (Metric.ball 0 R₀)] u.val.fst ∧
    ∀ (hd : 1 ≤ n - 1) (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R),
      ρ < R → R < R₀ →
      let α₀ := (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / γ)) / 2
      |average (section5SphereProbability (n - 1) hd ρ hρ) v - v 0| ≤
        ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (α₀ / 2) *
        |average (section5SphereProbability (n - 1) hd R hR) v - v 0| := by
  intro n hn R₀ ε γ hR₀ hε hγ B u hu
  exact (section5_homogeneous_smooth_representative_of_gt811 hGT811 (n - 1) R₀ ε γ hR₀ hε hγ
    u hu).elim fun v hv => ⟨v, hv.1, hv.2,
      section5_zero_mode_of_smooth_representative n hn R₀ ε γ hR₀ hε hγ u v hu hv.1 hv.2⟩

end PaperFormalization.Internal

end
