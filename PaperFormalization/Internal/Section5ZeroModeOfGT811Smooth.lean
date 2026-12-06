module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Average
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5SphereProbability
import PaperFormalization.Internal.Section5SphereScaling
import PaperFormalization.Internal.Section5RadialComparison
import PaperFormalization.Internal.Section5ScalarCalculusExponents
import PaperFormalization.Internal.Section5SphericalMeanODEUnconditional

/-!
# Zero-mode decay for a given smooth representative

For a homogeneous reduced solution `u` on `B_{R₀} ⊂ ℝ^{n-1}` and a smooth representative `v`
of `u`, the radius-`ρ` sphere averages of `v` satisfy the zero-mode decay estimate of
Lemma 5.4 (`zero_mode_of_smooth_representative_statement`).

Proof: `section5_spherical_mean_ode` gives the radial ODE for the
unit-sphere pullback mean `V`; `section5_exponents` gives `α₀ > 0` and its quadratic
identity; `section5_radial_zero_comparison` gives the comparison for `V`;
`section5_sphere_scaling` identifies `V ρ`, `V R` with the frozen radius-`ρ`, `R` sphere
averages, and the spherical-mean ODE gives `V 0 = v 0`.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Scaling of sphere averages: the radius-`r` sphere average is the unit-sphere average of the
pullback `θ ↦ v (r • θ)`. No regularity of `v` is needed. -/
theorem section5_sphere_average_scaling (d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr : 0 < r)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    average (section5SphereProbability d hd r hr) v =
      average (section5SphereProbability d hd 1 zero_lt_one) (fun θ => v (r • θ)) := by
  have he : MeasurableEmbedding (fun t : EuclideanSpace ℝ (Fin d) => r • t) :=
    measurableEmbedding_const_smul₀ hr.ne'
  rw [← section5_sphere_scaling d hd r hr, average_eq', average_eq',
    Measure.map_apply he.measurable MeasurableSet.univ, Set.preimage_univ,
    ← Measure.map_smul, he.integral_map]
  exact he.measurable.aemeasurable

/-- `zero_mode_of_smooth_representative_statement`: zero-mode decay
for a given smooth representative `v` of a homogeneous reduced solution. -/
theorem section5_zero_mode_of_smooth_representative :
  ∀ (n : ℕ), 2 ≤ n → ∀ (R₀ ε γ : ℝ), 0 < R₀ →
  ∀ (hε : 0 < ε) (hγ : 0 < γ),
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩
  ∀ (u : ↥(Sobolev.h1_subspace B)) (v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u (fun _ => 0) (fun _ => 0) →
  ContDiffOn ℝ ∞ v (Metric.ball 0 R₀) →
  v =ᵐ[volume.restrict (Metric.ball 0 R₀)] u.val.fst →
  ∀ (hd : 1 ≤ n - 1) (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R),
    ρ < R → R < R₀ →
    let α₀ := (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / γ)) / 2
    |average (section5SphereProbability (n - 1) hd ρ hρ) v - v 0| ≤
      ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (α₀ / 2) *
      |average (section5SphereProbability (n - 1) hd R hR) v - v 0| := by
  intro n hn R₀ ε γ hR₀ hε hγ B u v hu hv hae hd ρ R hρ hR hρR hRR α₀
  obtain ⟨hVreg, hV0, hV0', hode⟩ :=
    section5_spherical_mean_ode (n - 1) hd R₀ ε γ hR₀ hε hγ u v hu hv hae
  obtain ⟨hα₀, -, -, -, hquad₀, -⟩ := section5_exponents n hn γ hγ
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hquad : α₀ ^ 2 + ((n - 1 : ℕ) : ℝ) * α₀ = 2 / γ := by
    rw [hcast]; exact hquad₀
  have key := section5_radial_zero_comparison (n - 1) hd R₀ ε γ α₀ hR₀ hε hγ hα₀ hquad
    _ hVreg hV0' hode ρ R hρ hρR hRR
  rw [section5_sphere_average_scaling (n - 1) hd ρ hρ v,
    section5_sphere_average_scaling (n - 1) hd R hR v, ← hV0]
  exact key

end PaperFormalization.Internal

end
