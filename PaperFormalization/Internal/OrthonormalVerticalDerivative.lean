module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Vertical derivatives in orthonormal coordinates

The vertical coordinate direction has unit norm after an orthonormal change
of coordinates. The chain rule and the gradient representation of the
Fréchet derivative therefore bound the derivative along a vertical line by
the norm of the physical gradient.
-/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- At a differentiability point, the derivative along the actual vertical
line of an orthonormal chart is bounded by the physical gradient norm. -/
theorem abs_deriv_orthonormal_vertical_le_norm_gradient
    {d n : ℕ}
    (x : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (y : EuclideanSpace ℝ (Fin d)) (b t : ℝ)
    (hF : DifferentiableAt ℝ F
      (x + Q.symm (WithLp.toLp 2 (y, b + t)))) :
    |deriv (fun u ↦ F (x + Q.symm (WithLp.toLp 2 (y, b + u)))) t| ≤
      ‖gradient F (x + Q.symm (WithLp.toLp 2 (y, b + t)))‖ := by
  let A : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin d)) ℝ).symm.toContinuousLinearMap
  have hA_apply (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      A p = Q.symm (WithLp.toLp 2 p) := rfl
  have hpath : HasDerivAt
      (fun u : ℝ ↦ x + Q.symm (WithLp.toLp 2 (y, b + u)))
      (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)))) t := by
    simpa only [Function.comp_def, hA_apply, id_eq] using
      (A.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t y).prodMk ((hasDerivAt_id t).const_add b))).const_add x
  have hderiv :
      deriv (fun u ↦ F (x + Q.symm (WithLp.toLp 2 (y, b + u)))) t =
        fderiv ℝ F (x + Q.symm (WithLp.toLp 2 (y, b + t)))
          (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)))) :=
    (hF.hasFDerivAt.comp_hasDerivAt t hpath).deriv
  have hunit :
      ‖Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)))‖ = 1 := by
    rw [Q.symm.norm_map, WithLp.norm_toLp_snd, norm_one]
  rw [hderiv, ← inner_gradient_left]
  simpa only [hunit, mul_one] using
    abs_real_inner_le_norm
      (gradient F (x + Q.symm (WithLp.toLp 2 (y, b + t))))
      (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))))

end PaperFormalization.Internal

end
