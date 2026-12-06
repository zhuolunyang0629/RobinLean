module

public import PaperFormalization.Frozen.Section5ReducedSolution
import PaperFormalization.Internal.Section5ReducedLinearAux
import PaperFormalization.Internal.Section5ReducedLinearEquation
import PaperFormalization.Internal.Section5ReducedLinearTestData
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Linearity of the reduced weak equation -/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev PaperFormalization.Section5
open scoped ContDiff Topology

namespace PaperFormalization.Internal

/-- Linear combinations preserve the frozen reduced-solution predicate. -/
theorem section5_reduced_linear
    (d : ℕ) (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (ε μ γ : ℝ) (hε : 0 < ε) (hμ : 0 < μ) (hγ : 0 < γ)
    (u v : ↥(Sobolev.h1_subspace B))
    (F H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G K : EuclideanSpace ℝ (Fin d) → ℝ) (a b : ℝ)
    (hu : section5_is_reduced_solution B ε μ γ hε hμ hγ u F G)
    (hv : section5_is_reduced_solution B ε μ γ hε hμ hγ v H K) :
    section5_is_reduced_solution B ε μ γ hε hμ hγ (a • u + b • v)
      (fun t => a • F t + b • H t) (fun t => a * G t + b * K t) := by
  rcases hu with ⟨hFloc, hGloc, huTest⟩
  rcases hv with ⟨hHloc, hKloc, hvTest⟩
  refine ⟨(hFloc.smul a).add (hHloc.smul b),
    (hGloc.smul a).add (hKloc.smul b), ?_⟩
  intro ψ hψ hcompact hsupport
  let huData := huTest ψ hψ hcompact hsupport
  let hvData := hvTest ψ hψ hcompact hsupport
  let w : ↥(Sobolev.h1_subspace B) := a • u + b • v
  let hfirst := section5_reduced_linear_first_coordinate d B u v a b
  let hsecond := section5_reduced_linear_second_coordinate d B u v a b
  exact section5_reduced_linear_test_data d B ε μ γ u v w F H G K a b ψ
    hfirst hsecond huData.1 huData.2.1 huData.2.2.1 huData.2.2.2.1 huData.2.2.2.2
    hvData.1 hvData.2.1 hvData.2.2.1 hvData.2.2.2.1 hvData.2.2.2.2

end PaperFormalization.Internal

end
