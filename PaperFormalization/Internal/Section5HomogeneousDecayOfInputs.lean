module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.Order.LeftRightNhds
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Internal.Section5HomogeneousRepOfGT811Statement
public import PaperFormalization.Internal.Section5DYZ62Statement
import PaperFormalization.Internal.Section5HomogeneousRepOfGT811
import PaperFormalization.Internal.Section5RadialTrace

/-!
# Lemma 5.2 (T52, homogeneous decay), conditional on GT 8.11 and the DYZ Lemma 6.2 proposition

Both external inputs enter only as the premises `hGT811` and `hX62`; the statement after the
premises is the frozen `PaperFormalization.Section5.section5_homogeneous_decay` proposition
(`PaperFormalization/Frozen/Section5HomogeneousDecay.lean`), copied mechanically.

Proof: A01 (`section5_homogeneous_smooth_representative_of_gt811`, at `d = n - 1`) gives a smooth
representative `v`; A02 (`section5_continuous_h1_radial_trace`) gives `w` equal to `v` on the ball
with the radial L² trace; `w` is smooth on the ball by congruence, and `hX62` applied to `w` gives
the decay inequality.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Lemma 5.2 (T52) from the GT 8.11 and DYZ 6.2 propositions: the exact frozen statement. -/
theorem section5_homogeneous_decay_of_inputs (hGT811 : section5_a01_gt811_smooth_statement)
    (hX62 : section5_dyz62_statement) :
  ∀ (n : ℕ), 2 ≤ n → ∀ (hd : 1 ≤ n - 1) (R₀ ε γ : ℝ)
    (hR₀ : 0 < R₀) (hε : 0 < ε) (hγ : 0 < γ),
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩
  ∀ u : ↥(Sobolev.h1_subspace B),
  section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u (fun _ => 0) (fun _ => 0) →
  ∃ v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
    ContDiffOn ℝ ∞ v (Metric.ball 0 R₀) ∧
    v =ᵐ[volume.restrict (Metric.ball 0 R₀)] u.val.fst ∧
    MemLp v 2 (section5SphereProbability (n - 1) hd R₀ hR₀) ∧
    Tendsto (fun r : ℝ => eLpNorm
      (fun θ : EuclideanSpace ℝ (Fin (n - 1)) => v (r • θ) - v (R₀ • θ)) 2
      (section5SphereProbability (n - 1) hd 1 zero_lt_one))
      (𝓝[<] R₀) (𝓝 0) ∧
    ∀ (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R), ρ < R → R ≤ R₀ →
      let α := (-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2
      let μρ := section5SphereProbability (n - 1) hd ρ hρ
      let μR := section5SphereProbability (n - 1) hd R hR
      eLpNorm (fun t => v t - average μρ v) 2 μρ ≤
        ENNReal.ofReal ((ρ / R) ^ min α 1) *
          eLpNorm (fun t => v t - average μR v) 2 μR:= by
  intro n hn hd R₀ ε γ hR₀ hε hγ B u hu
  obtain ⟨v, hvs, hve⟩ :=
    section5_homogeneous_smooth_representative_of_gt811 hGT811 (n - 1) R₀ ε γ hR₀ hε hγ u hu
  obtain ⟨w, hwv, hw2, hwt⟩ := section5_continuous_h1_radial_trace (n - 1) hd R₀ hR₀ u v
    (hvs.continuousOn) hve
  have hwae : w =ᵐ[volume.restrict (Metric.ball 0 R₀)] v :=
    (ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall hwv)
  have hws : ContDiffOn ℝ ∞ w (Metric.ball 0 R₀) := hvs.congr hwv
  have hwae' : w =ᵐ[volume.restrict (Metric.ball 0 R₀)] u.val.fst := hwae.trans hve
  exact ⟨w, hws, hwae', hw2, hwt,
    hX62 n hn hd R₀ ε γ hR₀ hε hγ u w hu hws.continuousOn hwae' hw2 hwt⟩

end PaperFormalization.Internal

end
