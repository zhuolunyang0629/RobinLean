module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
import PaperFormalization.Internal.LocalEpigraph

/-!
# Local strict epigraphs in orthonormal coordinates

The actual coordinate map from the product space to the physical ambient space
is a homeomorphism. Transporting the local strict-epigraph frontier criterion
through this map identifies the physical frontier inside the given cylinder.
-/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- A local strict-epigraph description in translated linear-isometric coordinates
identifies the physical frontier at every point strictly inside the chart cylinder. -/
theorem mem_frontier_iff_eq_of_orthonormal_local_strict_epigraph
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (Q : E ≃ₗᵢ[ℝ] WithLp 2 (X × ℝ)) {r : ℝ}
    {φ : X → ℝ} (hφ : ContinuousOn φ (Metric.ball 0 r)) {Ω : Set E}
    (hΩ : ∀ (y : X) (t : ℝ), ‖y‖ < r → |t| < r →
      (x + Q.symm (WithLp.toLp 2 (y, t)) ∈ Ω ↔ φ y < t))
    {y : X} (hy : ‖y‖ < r) {t : ℝ} (ht : |t| < r) :
    (x + Q.symm (WithLp.toLp 2 (y, t)) ∈ frontier Ω ↔ φ y = t) := by
  let H : X × ℝ ≃ₜ E :=
    ((WithLp.homeomorphProd 2 X ℝ).symm.trans Q.symm.toHomeomorph).trans
      (Homeomorph.addLeft x)
  change (y, t) ∈ H ⁻¹' frontier Ω ↔ φ y = t
  rw [H.preimage_frontier]
  apply mem_frontier_iff_eq_of_local_strict_epigraph Metric.isOpen_ball hφ ?_
    (mem_ball_zero_iff.mpr hy) ht
  intro z hz s hs
  exact hΩ z s (mem_ball_zero_iff.mp hz) hs

end PaperFormalization.Internal

end
