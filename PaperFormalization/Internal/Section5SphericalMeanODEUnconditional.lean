module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.Average
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5SphereProbability
import PaperFormalization.Internal.Section5SphericalMeanODE
import PaperFormalization.Internal.Section5SphericalMeanCalculusMain

/-!
# Spherical-mean radial ODE without extra hypotheses

The spherical mean of a smooth representative of a homogeneous reduced solution satisfies the
expanded radial ODE and its flux form. This discharges the
calculus premise of `section5_spherical_mean_ode_of_calculus` and
`section5_spherical_mean_flux_of_calculus` with `section5_spherical_mean_calculus`.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- The expanded ODE form of the spherical-mean radial ODE, with no hypothesis beyond the source data. -/
theorem section5_spherical_mean_ode :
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
        2 / (γ * (ε + r ^ 2)) * V r = 0 :=
  section5_spherical_mean_ode_of_calculus section5_spherical_mean_calculus

end PaperFormalization.Internal

end
