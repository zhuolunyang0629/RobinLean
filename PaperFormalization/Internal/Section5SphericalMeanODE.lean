module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.Average
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5SphereProbability
import Mathlib.Tactic.NormNum
import PaperFormalization.Internal.Section5SphericalMeanWeakRadial
import PaperFormalization.Internal.Section5SphericalMeanFlux
import PaperFormalization.Internal.Section5SphericalMeanExpandedODE

/-!
# Section 5 spherical mean ODE assembly

Combines the spherical mean calculus identity with the weak radial equation
and flux conversion to obtain the frozen flux and expanded ODE statements.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The spherical mean satisfies the frozen expanded ODE, given its calculus identity. -/
theorem section5_spherical_mean_ode_of_calculus
    (hcalc : ∀ (d : ℕ) (hd : 1 ≤ d) (R : ℝ), 0 < R →
  ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
  ContDiffOn ℝ 2 v (Metric.ball 0 R) →
  let ν := section5SphereProbability d hd 1 zero_lt_one
  let V : ℝ → ℝ := fun r => average ν (fun θ => v (r • θ))
  ContDiffOn ℝ 2 V (Set.Ioo (-R) R) ∧ V 0 = v 0 ∧ deriv V 0 = 0 ∧
    (∀ r ∈ Set.Ioo (-R) R, V (-r) = V r) ∧
    (∀ r ∈ Set.Ioo (-R) R,
      deriv V r = average ν (fun θ => fderiv ℝ v (r • θ) θ)) ∧
    (∀ r ∈ Set.Ioo (-R) R,
      deriv (deriv V) r =
        average ν (fun θ => (fderiv ℝ (fderiv ℝ v) (r • θ) θ) θ))) :
    ∀ (d : ℕ) (hd : 1 ≤ d) (R ε γ : ℝ),
  0 < R → ∀ (hε : 0 < ε) (hγ : 0 < γ),
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  ∀ (u : ↥(Sobolev.h1_subspace B)) (v : EuclideanSpace ℝ (Fin d) → ℝ),
  section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u (fun _ => 0) (fun _ => 0) →
  ContDiffOn ℝ ∞ v (Metric.ball 0 R) →
  v =ᵐ[volume.restrict (Metric.ball 0 R)] u.val.fst →
  let V : ℝ → ℝ := fun r => average (section5SphereProbability d hd 1 zero_lt_one)
    (fun θ => v (r • θ))
  ContDiffOn ℝ 2 V (Set.Ioo (-R) R) ∧ V 0 = v 0 ∧ deriv V 0 = 0 ∧
    ∀ r ∈ Set.Ioo 0 R,
      deriv (deriv V) r + (((d : ℝ) - 1) / r + 2 * r / (ε + r ^ 2)) * deriv V r -
        2 / (γ * (ε + r ^ 2)) * V r = 0 := by
  intro d hd R ε γ hR hε hγ B u v hsol hv hrep V
  have hcal := hcalc d hd R hR v
    (hv.of_le (by norm_num : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
  rcases hcal with ⟨hVreg, hVzero, hVzeroDeriv, _, _, _⟩
  have hweak := section5_spherical_mean_weak_radial_of_calculus
    hcalc d hd R ε γ hR hε hγ u v hsol hv hrep
  have hflux := section5_flux_of_weak_radial d R ε γ V hVreg hweak
  have hode := section5_expanded_ode_of_flux d hd R ε γ hR hε hγ V hVreg hflux
  exact ⟨hVreg, hVzero, hVzeroDeriv, hode⟩

end PaperFormalization.Internal
