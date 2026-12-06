module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Area factor of a scalar graph's linear parametrization

An orthonormal Gram matrix is the identity plus a rank-one matrix. The matrix
determinant lemma gives the exact factor, including zero-dimensional domains.
-/

set_option autoImplicit false

public section
open scoped InnerProductSpace
open MeasureTheory
namespace PaperFormalization.Internal

/-- The linear graph map in orthonormal physical coordinates. -/
@[expose] noncomputable def graphAreaLinearMap {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : F ≃ₗᵢ[ℝ] WithLp 2 (E × ℝ)) (w : E →L[ℝ] ℝ) : E →ₗ[ℝ] F :=
  Q.symm.toLinearEquiv.toLinearMap.comp
    ((WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toLinearMap.comp
      (LinearMap.id.prod w.toLinearMap))

@[simp] theorem graphAreaLinearMap_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : F ≃ₗᵢ[ℝ] WithLp 2 (E × ℝ)) (w : E →L[ℝ] ℝ) (t : E) :
    graphAreaLinearMap Q w t = Q.symm (WithLp.toLp 2 (t, w t)) := rfl

/-- The Euclidean area factor of a linear scalar graph is the Japanese bracket
of the operator norm of its slope. -/
theorem normDet_graphAreaLinearMap {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Q : F ≃ₗᵢ[ℝ] WithLp 2 (E × ℝ)) (w : E →L[ℝ] ℝ) :
    (graphAreaLinearMap Q w).normDet = Real.sqrt (1 + ‖w‖ ^ 2) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have hgram : Matrix.gram ℝ (fun i => graphAreaLinearMap Q w (b i)) =
      1 + Matrix.replicateCol Unit (fun i => w (b i)) *
        Matrix.replicateRow Unit (fun i => w (b i)) := by
    ext i j
    simp [Matrix.gram_apply, graphAreaLinearMap_apply,
      orthonormal_iff_ite.mp b.orthonormal, Matrix.mul_apply, Matrix.one_apply,
      WithLp.prod_inner_apply, mul_comm]
  have hsq : (graphAreaLinearMap Q w).normDet ^ 2 = 1 + ‖w‖ ^ 2 := by
    have hs := (graphAreaLinearMap Q w).normDet_sq_eq_det_gram b
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hs
    rw [hs, hgram,
      Matrix.det_one_add_replicateCol_mul_replicateRow]
    rw [b.norm_dual w]
    simp [dotProduct, pow_two]
  rw [← hsq, Real.sqrt_sq (graphAreaLinearMap Q w).normDet_nonneg]

end PaperFormalization.Internal
