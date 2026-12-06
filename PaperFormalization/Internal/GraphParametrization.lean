module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Lipschitz bounds for graph parametrizations in orthonormal coordinates

The product graph map is Lipschitz in the maximum norm. Passing to the
Euclidean product norm changes its constant by the fixed product comparison
factor; an orthonormal change of coordinates and translation preserve it.
-/

set_option autoImplicit false

public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

/-- A Lipschitz graph remains Lipschitz after passing to the Euclidean product
norm, applying a linear isometry equivalence, and translating. The displayed
finite constant depends only on the Lipschitz constant of the graph function. -/
theorem lipschitzOnWith_graph_parametrization
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (Q : E ≃ₗᵢ[ℝ] WithLp 2 (X × ℝ))
    {K : ℝ≥0} {φ : X → ℝ} {s : Set X} (hφ : LipschitzOnWith K φ s) :
    LipschitzOnWith ((2 : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal * max 1 K)
      (fun y ↦ x + Q.symm (WithLp.toLp 2 (y, φ y))) s := by
  have hpair : LipschitzOnWith (max 1 K) (fun y : X ↦ (y, φ y)) s :=
    LipschitzWith.id.lipschitzOnWith.prodMk hφ
  have hgraph :
      LipschitzOnWith ((2 : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal * max 1 K)
        (fun y : X ↦ WithLp.toLp 2 (y, φ y)) s :=
    (WithLp.prod_lipschitzWith_toLp 2 X ℝ).comp_lipschitzOnWith hpair
  simpa only [Function.comp_def, one_mul] using
    (isometry_add_left x).lipschitzWith.comp_lipschitzOnWith
      (Q.symm.lipschitzWith.comp_lipschitzOnWith hgraph)

end PaperFormalization.Internal

end
