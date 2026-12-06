module

public import PaperFormalization.Internal.GT836DirichletChartDeriv
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.Determinant

/-! # Outer Dirichlet estimate, chart derivative: constant Jacobian determinant

Matrix determinant lemma `det (id + w ⊗ φ) = 1 + φ w`; `DΨ(z) = DΨ(z') ∘ (id + w ⊗ φ)` with
`w = K(0, 1/(s(M+1)))` and `φ w = 0`, so `det DΨ` is constant. -/

set_option autoImplicit false

public section

open Filter Set
open scoped NNReal Topology

namespace PaperFormalization.Internal.GT836V11

/-- Matrix determinant lemma for a rank-one perturbation of the identity:
`det (id + w ⊗ φ) = 1 + φ w`. -/
theorem det_id_add_smulRight {n : ℕ} (φ : E n →L[ℝ] ℝ) (w : E n) :
    LinearMap.det (((ContinuousLinearMap.id ℝ (E n) + φ.smulRight w : E n →L[ℝ] E n)) :
      E n →ₗ[ℝ] E n) = 1 + φ w := by
  classical
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (((ContinuousLinearMap.id ℝ (E n) + φ.smulRight w : E n →L[ℝ] E n)) : E n →ₗ[ℝ] E n) =
      1 + Matrix.replicateCol Unit (fun i => w i) *
        Matrix.replicateRow Unit (fun k => φ (EuclideanSpace.single k 1)) := by
    ext i k
    rw [LinearMap.toMatrix_apply]
    simp [Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, PiLp.single_apply, mul_comm]
  rw [hM, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  have hw : w = ∑ k, w k • (EuclideanSpace.single k (1 : ℝ) : E n) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
    simp
  conv_rhs => rw [hw]
  simp [dotProduct, map_sum, map_smul, mul_comm]

/-- The chart derivative maps `w = K(0, 1/(s(M+1)))` to the frame normal `Q⁻¹(0, 1)`. -/
theorem chartDeriv_normal {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M : ℝ}
    (hsM : s * (M + 1) ≠ 0) (z : E n) :
    chartDeriv Q K b s M z (K (WithLp.toLp 2 ((0 : E (n - 1)), 1 / (s * (M + 1))))) =
      Q.symm (WithLp.toLp 2 ((0 : E (n - 1)), (1 : ℝ))) := by
  rw [chartDeriv_apply, LinearIsometryEquiv.symm_apply_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, smul_zero, map_zero, zero_add]
  rw [mul_one_div, div_self hsM]

/-- Rank-one structure of chart derivatives: `DΨ(z) = DΨ(z') ∘ (id + w ⊗ φ)` with
`w = K(0, 1/(s(M+1)))` and `φ = (Db(s Y z) − Db(s Y z')) ∘ (s Y)`. -/
theorem chartDeriv_eq_comp {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M : ℝ}
    (hsM : s * (M + 1) ≠ 0) (z z' : E n) :
    chartDeriv Q K b s M z = (chartDeriv Q K b s M z').comp
      (ContinuousLinearMap.id ℝ (E n) +
        ((fderiv ℝ b (s • (K.symm z).fst) - fderiv ℝ b (s • (K.symm z').fst)).comp
          (s • (WithLp.fstL 2 ℝ (E (n - 1)) ℝ).comp
            K.symm.toContinuousLinearEquiv.toContinuousLinearMap)).smulRight
          (K (WithLp.toLp 2 ((0 : E (n - 1)), 1 / (s * (M + 1)))))) := by
  ext1 v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_add,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, map_smul,
    chartDeriv_normal Q K b hsM z', ← sub_eq_iff_eq_add', ← ContinuousLinearMap.sub_apply,
    chartDeriv_sub_apply]
  have e : (WithLp.toLp 2 ((0 : E (n - 1)),
      (fderiv ℝ b (s • (K.symm z).fst) - fderiv ℝ b (s • (K.symm z').fst))
        (s • (K.symm v).fst)) : WithLp 2 (E (n - 1) × ℝ)) =
      WithLp.toLp 2 ((((fderiv ℝ b (s • (K.symm z).fst) - fderiv ℝ b (s • (K.symm z').fst)).comp
          (s • (WithLp.fstL 2 ℝ (E (n - 1)) ℝ).comp
            K.symm.toContinuousLinearEquiv.toContinuousLinearMap)) v) •
        ((0 : E (n - 1)), (1 : ℝ))) := by
    rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    rfl
  rw [e, WithLp.toLp_smul, map_smul]

/-- The chart Jacobian determinant is constant. -/
theorem det_chartDeriv_eq {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n) (b : E (n - 1) → ℝ) {s M : ℝ}
    (hsM : s * (M + 1) ≠ 0) (z z' : E n) :
    LinearMap.det ((chartDeriv Q K b s M z : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) =
      LinearMap.det ((chartDeriv Q K b s M z' : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) := by
  rw [chartDeriv_eq_comp Q K b hsM z z', ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    det_id_add_smulRight]
  have h0 : ((fderiv ℝ b (s • (K.symm z).fst) - fderiv ℝ b (s • (K.symm z').fst)).comp
      (s • (WithLp.fstL 2 ℝ (E (n - 1)) ℝ).comp
        K.symm.toContinuousLinearEquiv.toContinuousLinearMap))
      (K (WithLp.toLp 2 ((0 : E (n - 1)), 1 / (s * (M + 1))))) = 0 := by
    show (fderiv ℝ b (s • (K.symm z).fst) - fderiv ℝ b (s • (K.symm z').fst))
      (s • (K.symm (K (WithLp.toLp 2 ((0 : E (n - 1)), 1 / (s * (M + 1)))))).fst) = 0
    simp only [LinearIsometryEquiv.symm_apply_apply, WithLp.toLp_fst, smul_zero, map_zero]
  rw [h0, add_zero, mul_one]

end PaperFormalization.Internal.GT836V11

end
