module

public import PaperFormalization.Internal.Section5L56Statements3
public import PaperFormalization.Internal.Section5L56Statements4
public import PaperFormalization.Internal.Section5L56Statements5
public import PaperFormalization.Internal.Section5L56ForcingArith
public import PaperFormalization.Internal.Section5L56ForcingBall
public import PaperFormalization.Internal.Section5L56ForcingCore
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section5ReducedSolution
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Lemma 5.6: the forcing package

`section5_l56_forcing_package_of` proves `section5_l56_forcing_package_of_statement` (the forcing package from the full-ball
reduced package and the ENNReal absorption lemma; with the premise `(∀ i, 0 < k i) →`), and
`section5_l56_forcing_package` proves `section5_l56_forcing_package_statement`: the Section 4 block for
`(gNew, w)` with constant `C₄` and the forcing bounds of `section5_affine_forcing_bounds`-shape with constant `C₆` give the physical
Lemma 5.6 tail for every `C ≥ C₄ + C₆`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The forcing package, from the full-ball reduced package and the ENNReal absorption lemma. -/
theorem section5_l56_forcing_package_of : section5_l56_forcing_package_of_statement := by
  intro hL6 hL7 n hn W hb hl a Q ε R₀ γ μ hε hR₀ hγ hμ β C₄ C₆ h k g gNew w hC₄ hC₆ hk hgc hS4
    hforce C hC
  unfold section5_l56_s4_block at hS4
  unfold section5_l56_tail
  intro δ X vFlat
  obtain ⟨Y, hY, DV, hVm, hDVm, hVw, B, hB, b, Db, hbm, hDbm, hbw, F, G₁, G₂, hFm, hG₁m, hG₂li,
    hae, htest⟩ := hS4
  have hL6' := hL6 (n - 1) R₀ ε μ γ hR₀ hε hμ hγ B hB b Db F G₁ G₂ hbm hDbm hbw hFm hG₁m hG₂li htest
  obtain ⟨vbar, hvb, hvD, hred⟩ := hL6'
  rw [hB] at hFm hG₁m hG₂li hae
  have hGc : ContinuousOn (fun t => -γ⁻¹ * (g 0 t - g 0 0 + g 1 t - g 1 0))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀) :=
    continuousOn_const.mul ((((hgc 0).sub continuousOn_const).add (hgc 1)).sub continuousOn_const)
  have hex := section5_l56_tilde_exists R₀ μ γ G₂ _ hG₂li hGc
  obtain ⟨Gt₂, hGt₂li, hGt₂⟩ := hex
  have : IsFiniteMeasure (volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hG1li : LocallyIntegrableOn G₁ (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hG₁m.integrable one_le_two).locallyIntegrable
  have hGt1li : LocallyIntegrableOn (fun t => G₁ t + G₂ t - Gt₂ t)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀) volume :=
    (hG1li.add hG₂li).sub hGt₂li
  refine ⟨Y, hY, DV, hVm, hDVm, hVw, ?_⟩
  intro ball
  refine ⟨vbar, ?_⟩
  intro v d p c e s T tr
  refine ⟨F, G₁, G₂, fun t => G₁ t + G₂ t - Gt₂ t, Gt₂, hFm, hG₁m, hG₂li, hGt1li, hGt₂li, ?_, ?_⟩
  · exact section5_l56_reduced_congr _ ε μ γ hε hμ hγ vbar F (fun t => G₁ t + G₂ t) _
      (fun t => sub_add_cancel _ _) hred
  · exact section5_l56_forcing_ae_core ε R₀ γ μ C C₄ C₆ β k hε hC₄ hC₆ hk hC hL7 v d p c e s tr g
      gNew b Db F G₁ G₂ (fun t => G₁ t + G₂ t - Gt₂ t) Gt₂ vbar.val.fst vbar.val.snd hae hvb hvD
      hforce hGt₂ (fun _ => rfl)

/-- The forcing package (with the premise `(∀ i, 0 < k i) →`). -/
theorem section5_l56_forcing_package : section5_l56_forcing_package_statement :=
  section5_l56_forcing_package_of section5_l56_reduced_ball_package section5_l56_tilde_forcing_arith

end PaperFormalization.Internal

end
