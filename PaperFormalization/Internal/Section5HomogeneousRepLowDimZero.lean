module

public import PaperFormalization.Frozen.Section5WeightedNorm
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5H10
public import PaperFormalization.Frozen.Section5QuadraticGap
public import PaperFormalization.Frozen.Section5AffineCoefficients
public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators
open PaperFormalization PaperFormalization.Section5
public section

namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))

/-- Exact dimension-zero specialization of A01. Every function on the
one-point ambient Euclidean space has a constant smooth representative. -/
theorem section5_a01_dim_zero : ∀ (R ε γ : ℝ),
  0 < R → ∀ (hε : 0 < ε) (hγ : 0 < γ),
  let B : O 0 := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  ∀ u : ↥(Sobolev.h1_subspace B),
  section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u (fun _ => 0) (fun _ => 0) →
  ∃ v : E 0 → ℝ, ContDiffOn ℝ ∞ v (Metric.ball 0 R) ∧
    v =ᵐ[volume.restrict (Metric.ball 0 R)] u.val.fst := by
  intro R ε γ _hR hε hγ B u _hu
  refine ⟨fun _ => u.val.fst 0, contDiffOn_const, ?_⟩
  exact Filter.Eventually.of_forall fun x => congrArg (fun y => u.val.fst y)
    (Subsingleton.elim 0 x)

end PaperFormalization.Internal
