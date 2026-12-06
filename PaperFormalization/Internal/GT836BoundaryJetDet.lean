module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Boundary jet: the determinant of `I + e gᵀ - g eᵀ`

For `g ⊥ e_j`, the linear map `x ↦ x + ⟪g, x⟫ e_j - x_j g` has determinant `1 + ‖g‖²`
(matrix determinant lemma `det (1 + U V) = det (1 + V U)` with a `2 × 2` right-hand side). -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal BigOperators

namespace PaperFormalization.Internal

/-- Coordinates of the boundary-jet linear map on the standard basis. -/
theorem gt836V05a_apply_single {n : ℕ} (j : Fin n) (g : EuclideanSpace ℝ (Fin n))
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : ∀ x, L x = x + inner ℝ g x • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) -
      x j • g) (i k : Fin n) :
    (L (PiLp.single 2 k (1 : ℝ))) i =
      (if i = k then 1 else 0) + g k * (if i = j then 1 else 0) -
        (if k = j then 1 else 0) * g i := by
  rw [hL]
  have h1 : inner ℝ g (PiLp.single 2 k (1 : ℝ) : EuclideanSpace ℝ (Fin n)) = g k := by
    have := EuclideanSpace.inner_single_right k (1 : ℝ) g
    simpa using this
  rw [h1]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs <;> subst_vars <;> simp_all

/-- Deleting the normal coordinate is subtracting the normal component. -/
theorem gt836V05a_proj_eq {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (WithLp.toLp 2 (fun i => if i = j then 0 else x i) : EuclideanSpace ℝ (Fin n)) =
      x - x j • PiLp.single 2 j (1 : ℝ) := by
  ext i
  by_cases hi : i = j
  · subst hi
    simp
  · simp [hi]

/-- `det (I + e gᵀ - g eᵀ) = 1 + ‖g‖²` for `g ⊥ e`. -/
theorem gt836V05a_det_eq {n : ℕ} (j : Fin n) (g : EuclideanSpace ℝ (Fin n)) (hgj : g j = 0)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : ∀ x, L x = x + inner ℝ g x • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin n)) -
      x j • g) :
    LinearMap.det L.toLinearMap = 1 + ‖g‖ ^ 2 := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let U : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun i a => ![if i = j then 1 else 0, -g i] a
  let V : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun a k => ![g k, if k = j then 1 else 0] a
  have hM : LinearMap.toMatrix b b L.toLinearMap = 1 + U * V := by
    ext i k
    rw [LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
    rw [gt836V05a_apply_single j g L hL]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two, U, V,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [← LinearMap.det_toMatrix b, hM, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  have hn : ‖g‖ ^ 2 = ∑ i, g i * g i := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => sq (g i)
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, U, V, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp [mul_ite, ite_mul, hgj, hn]

end PaperFormalization.Internal

end
