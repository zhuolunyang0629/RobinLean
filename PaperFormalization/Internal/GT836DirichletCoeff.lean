module

public import PaperFormalization.Internal.GT836DirichletChart
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Outer Dirichlet estimate, Step 3: linear algebra of the coefficient matrix `|det P| · N Nᵀ`

`Dχ(Ψ z) ∘ DΨ(z) = id`, the Hadamard-type bound `|det T| ≤ n! ‖T‖ⁿ`, the Gram identity, ellipticity,
the determinant lower bound from a bounded left inverse, and the entry bound. -/

set_option autoImplicit false

public section

open Set
open scoped NNReal Topology

namespace PaperFormalization.Internal.GT836V11

/-- `Dχ(Ψ z) ∘ DΨ(z) = id` from `χ ∘ Ψ = id` on an open set. -/
theorem fderiv_inv_comp_of_open {n : ℕ} {Y : Set (E n)} {Ψ χ : E n → E n} (hYo : IsOpen Y)
    (hχΨ : ∀ y ∈ Y, χ (Ψ y) = y) {z : E n} (hz : z ∈ Y)
    (hΨd : DifferentiableAt ℝ Ψ z) (hχd : DifferentiableAt ℝ χ (Ψ z)) :
    (fderiv ℝ χ (Ψ z)).comp (fderiv ℝ Ψ z) = ContinuousLinearMap.id ℝ (E n) := by
  have h1 : HasFDerivAt (χ ∘ Ψ) ((fderiv ℝ χ (Ψ z)).comp (fderiv ℝ Ψ z)) z :=
    hχd.hasFDerivAt.comp z hΨd.hasFDerivAt
  have heq : χ ∘ Ψ =ᶠ[𝓝 z] id :=
    Filter.eventuallyEq_of_mem (hYo.mem_nhds hz) (fun y hy => hχΨ y hy)
  have h2 : HasFDerivAt (χ ∘ Ψ) (ContinuousLinearMap.id ℝ (E n)) z :=
    (hasFDerivAt_id z).congr_of_eventuallyEq heq
  exact h1.unique h2

/-- Coordinates of `T eⱼ` are bounded by `‖T‖`. -/
theorem abs_apply_single_le {n : ℕ} (T : E n →L[ℝ] E n) (i j : Fin n) :
    |(T (PiLp.single 2 j (1 : ℝ))) i| ≤ ‖T‖ := by
  calc |(T (PiLp.single 2 j (1 : ℝ))) i| = ‖(T (PiLp.single 2 j (1 : ℝ))) i‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ‖T (PiLp.single 2 j (1 : ℝ))‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖T‖ * ‖(PiLp.single 2 j (1 : ℝ) : E n)‖ := T.le_opNorm _
    _ = ‖T‖ := by rw [PiLp.norm_single, norm_one, mul_one]

/-- Hadamard-type bound `|det T| ≤ n! ‖T‖ⁿ`. -/
theorem abs_det_le_factorial {n : ℕ} (T : E n →L[ℝ] E n) :
    |LinearMap.det (T : E n →ₗ[ℝ] E n)| ≤ (n.factorial : ℝ) * ‖T‖ ^ n := by
  classical
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  have hent : ∀ i j, AbsoluteValue.abs (LinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (T : E n →ₗ[ℝ] E n) i j) ≤ ‖T‖ := by
    intro i j
    rw [LinearMap.toMatrix_apply, AbsoluteValue.abs_apply]
    simpa using abs_apply_single_le T i j
  have h := Matrix.det_le hent
  simpa [Fintype.card_fin, nsmul_eq_mul] using h

/-- Gram identity `Σᵢ Σₖ (Σₗ (N eₗ)ᵢ (N eₗ)ₖ) ξᵢ ξₖ = ‖N† ξ‖²`. -/
theorem gram_eq {n : ℕ} (N : E n →L[ℝ] E n) (ξ : E n) :
    ∑ i, ∑ k, (∑ l, (N (PiLp.single 2 l (1 : ℝ))) i * (N (PiLp.single 2 l (1 : ℝ))) k) *
      ξ i * ξ k = ‖ContinuousLinearMap.adjoint N ξ‖ ^ 2 := by
  have hadj : ∀ l, (ContinuousLinearMap.adjoint N ξ) l =
      ∑ i, (N (PiLp.single 2 l (1 : ℝ))) i * ξ i := by
    intro l
    have h1 := ContinuousLinearMap.adjoint_inner_right N (PiLp.single 2 l (1 : ℝ)) ξ
    rw [← EuclideanSpace.single, EuclideanSpace.inner_single_left] at h1
    simp only [map_one, one_mul] at h1
    rw [h1, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, hadj]
  calc ∑ i, ∑ k, (∑ l, (N (PiLp.single 2 l (1 : ℝ))) i * (N (PiLp.single 2 l (1 : ℝ))) k) *
        ξ i * ξ k
      = ∑ i, ∑ k, ∑ l, (N (PiLp.single 2 l (1 : ℝ))) i * ξ i *
          ((N (PiLp.single 2 l (1 : ℝ))) k * ξ k) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ = ∑ i, ∑ l, ∑ k, (N (PiLp.single 2 l (1 : ℝ))) i * ξ i *
          ((N (PiLp.single 2 l (1 : ℝ))) k * ξ k) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ k, (N (PiLp.single 2 l (1 : ℝ))) i * ξ i *
          ((N (PiLp.single 2 l (1 : ℝ))) k * ξ k) := Finset.sum_comm
    _ = ∑ l, (∑ i, (N (PiLp.single 2 l (1 : ℝ))) i * ξ i) ^ 2 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [sq, Finset.sum_mul_sum]

/-- Ellipticity of `|det P| · N Nᵀ` when `N ∘ P = id`, `‖P‖ ≤ L` and `|det P| ≥ d ≥ 0`. -/
theorem gram_elliptic {n : ℕ} (P N : E n →L[ℝ] E n)
    (hNP : N.comp P = ContinuousLinearMap.id ℝ (E n)) {L d : ℝ} (hL0 : 0 < L) (hP : ‖P‖ ≤ L)
    (hd0 : 0 ≤ d) (hd : d ≤ |LinearMap.det (P : E n →ₗ[ℝ] E n)|) (ξ : E n) :
    d / L ^ 2 * ‖ξ‖ ^ 2 ≤
      ∑ i, ∑ k, (|LinearMap.det (P : E n →ₗ[ℝ] E n)| *
        ∑ l, (N (PiLp.single 2 l (1 : ℝ))) i * (N (PiLp.single 2 l (1 : ℝ))) k) * ξ i * ξ k := by
  have hsum : ∑ i, ∑ k, (|LinearMap.det (P : E n →ₗ[ℝ] E n)| *
        ∑ l, (N (PiLp.single 2 l (1 : ℝ))) i * (N (PiLp.single 2 l (1 : ℝ))) k) * ξ i * ξ k =
      |LinearMap.det (P : E n →ₗ[ℝ] E n)| * ‖ContinuousLinearMap.adjoint N ξ‖ ^ 2 := by
    rw [← gram_eq N ξ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum]
  set w := ContinuousLinearMap.adjoint N ξ with hw
  have hξ : ξ = ContinuousLinearMap.adjoint P w := by
    have h := congrArg ContinuousLinearMap.adjoint hNP
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] at h
    have := congrArg (fun T : E n →L[ℝ] E n => T ξ) h
    simpa [hw] using this.symm
  have hnorm : ‖ξ‖ ≤ L * ‖w‖ := by
    calc ‖ξ‖ = ‖ContinuousLinearMap.adjoint P w‖ := by rw [← hξ]
      _ ≤ ‖ContinuousLinearMap.adjoint P‖ * ‖w‖ := (ContinuousLinearMap.adjoint P).le_opNorm w
      _ = ‖P‖ * ‖w‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ L * ‖w‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
  have hsq : ‖ξ‖ ^ 2 ≤ L ^ 2 * ‖w‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hL2 : 0 < L ^ 2 := by positivity
  calc d / L ^ 2 * ‖ξ‖ ^ 2 ≤ d / L ^ 2 * (L ^ 2 * ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (div_nonneg hd0 hL2.le)
    _ = d * ‖w‖ ^ 2 := by field_simp
    _ ≤ |LinearMap.det (P : E n →ₗ[ℝ] E n)| * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hd (sq_nonneg _)

/-- Determinant lower bound `|det P| ≥ 1 / (n! Lⁿ)` from a left inverse `N` with `‖N‖ ≤ L`. -/
theorem abs_det_ge_of_left_inv {n : ℕ} (P N : E n →L[ℝ] E n)
    (hNP : N.comp P = ContinuousLinearMap.id ℝ (E n)) {L : ℝ} (hL0 : 0 < L) (hN : ‖N‖ ≤ L) :
    1 / ((n.factorial : ℝ) * L ^ n) ≤ |LinearMap.det (P : E n →ₗ[ℝ] E n)| := by
  have hdet : LinearMap.det (N : E n →ₗ[ℝ] E n) * LinearMap.det (P : E n →ₗ[ℝ] E n) = 1 := by
    rw [← LinearMap.det_comp]
    have : (N : E n →ₗ[ℝ] E n) ∘ₗ (P : E n →ₗ[ℝ] E n) = LinearMap.id := by
      rw [← ContinuousLinearMap.toLinearMap_comp, hNP]
      rfl
    rw [this, LinearMap.det_id]
  have hNle : |LinearMap.det (N : E n →ₗ[ℝ] E n)| ≤ (n.factorial : ℝ) * L ^ n :=
    (abs_det_le_factorial N).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hN n) (Nat.cast_nonneg _))
  have hNpos : 0 < |LinearMap.det (N : E n →ₗ[ℝ] E n)| := by
    rw [abs_pos]
    intro h
    rw [h, zero_mul] at hdet
    exact zero_ne_one hdet
  have habs : |LinearMap.det (N : E n →ₗ[ℝ] E n)| * |LinearMap.det (P : E n →ₗ[ℝ] E n)| = 1 := by
    rw [← abs_mul, hdet, abs_one]
  have hP : |LinearMap.det (P : E n →ₗ[ℝ] E n)| = 1 / |LinearMap.det (N : E n →ₗ[ℝ] E n)| := by
    field_simp
    linarith
  rw [hP]
  exact one_div_le_one_div_of_le hNpos hNle

/-- Entry bound for `|det P| · N Nᵀ`. -/
theorem gram_entry_abs_le {n : ℕ} (P N : E n →L[ℝ] E n) {L D : ℝ} (hN : ‖N‖ ≤ L)
    (hD : |LinearMap.det (P : E n →ₗ[ℝ] E n)| ≤ D) (i k : Fin n) :
    |(|LinearMap.det (P : E n →ₗ[ℝ] E n)| *
        ∑ l, (N (PiLp.single 2 l (1 : ℝ))) i * (N (PiLp.single 2 l (1 : ℝ))) k)| ≤
      D * (n * L ^ 2) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hN
  rw [abs_mul, abs_abs]
  refine mul_le_mul hD ?_ (abs_nonneg _) ((abs_nonneg _).trans hD)
  calc |∑ l, (N (PiLp.single 2 l (1 : ℝ))) i * (N (PiLp.single 2 l (1 : ℝ))) k|
      ≤ ∑ l, |(N (PiLp.single 2 l (1 : ℝ))) i * (N (PiLp.single 2 l (1 : ℝ))) k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin n, L ^ 2 := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul, sq]
        exact mul_le_mul ((abs_apply_single_le N i l).trans hN)
          ((abs_apply_single_le N k l).trans hN) (abs_nonneg _) hL
    _ = n * L ^ 2 := by simp

end PaperFormalization.Internal.GT836V11

end
