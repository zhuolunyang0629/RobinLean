module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5SphereProbability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.Order.LeftRightNhds

/-! Dong–Yang–Zhu, Gradient estimates for the conductivity problem with imperfect
bonding interfaces, J. Reine Angew. Math. 830 (2026) 101–139; checked version
arXiv:2409.05652v2, Lemma 6.2, p. 23, with exponent (6.1) and sphere averages, p. 22.
Homogeneous equation (6.5) on the ball B_{R₀} ⊂ ℝ^{n-1}, n ≥ 2, for an H¹ weak
solution (reduced predicate with μ = 1, F = 0, G = 0). Sphere values are those of a
continuous representative in the open ball and, on ∂B_{R₀}, of its L² radial trace.
Coefficient one, exponent min(α, 1), all radii 0 < ρ < R ≤ R₀. -/

public section

namespace PaperFormalization.External

axiom DYZ62Decay :
∀ (n : ℕ), 2 ≤ n →
  ∀ (hd : 1 ≤ n - 1) (R₀ ε γ : ℝ) (hR₀ : 0 < R₀) (hε : 0 < ε) (hγ : 0 < γ),
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩
  ∀ (u : ↥(PaperFormalization.Sobolev.h1_subspace B))
    (v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
  PaperFormalization.Section5.section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u
    (fun _ => 0) (fun _ => 0) →
  ContinuousOn v (Metric.ball 0 R₀) →
  Filter.EventuallyEq
    (MeasureTheory.ae (MeasureTheory.volume.restrict (Metric.ball 0 R₀))) v u.val.fst →
  MeasureTheory.MemLp v 2
    (PaperFormalization.Section5.section5SphereProbability (n - 1) hd R₀ hR₀) →
  Filter.Tendsto (fun r : ℝ => MeasureTheory.eLpNorm
    (fun θ : EuclideanSpace ℝ (Fin (n - 1)) => v (r • θ) - v (R₀ • θ)) 2
    (PaperFormalization.Section5.section5SphereProbability (n - 1) hd 1 zero_lt_one))
    (nhdsWithin R₀ (Set.Iio R₀)) (nhds 0) →
  ∀ (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R), ρ < R → R ≤ R₀ →
    let α := (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / γ))) / 2
    let νρ := PaperFormalization.Section5.section5SphereProbability (n - 1) hd ρ hρ
    let νR := PaperFormalization.Section5.section5SphereProbability (n - 1) hd R hR
    MeasureTheory.eLpNorm (fun t => v t - MeasureTheory.average νρ v) 2 νρ ≤
      ENNReal.ofReal ((ρ / R) ^ min α 1) *
        MeasureTheory.eLpNorm (fun t => v t - MeasureTheory.average νR v) 2 νR

end PaperFormalization.External

end
