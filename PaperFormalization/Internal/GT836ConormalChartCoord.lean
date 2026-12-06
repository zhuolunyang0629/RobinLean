module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Conormal chart: Euclidean coordinate and gradient identities -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem gt836_chart_apply_eq_sum {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (B x) i = ∑ l, x l * (B (PiLp.single 2 l (1 : ℝ))) i := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x]
  simp [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply]

theorem gt836_chart_scalar_apply_eq_sum {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    L v = ∑ k, v k * L (PiLp.single 2 k (1 : ℝ)) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  simp [map_sum, map_smul]

theorem gt836_chart_inner_gradient {n : ℕ} (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (y v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (gradient b y) v = fderiv ℝ b y v := by
  simp only [gradient, InnerProductSpace.toDual_symm_apply]

theorem gt836_chart_gradient_apply {n : ℕ} (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (gradient b y) i = fderiv ℝ b y (PiLp.single 2 i (1 : ℝ)) := by
  rw [← gt836_chart_inner_gradient, EuclideanSpace.inner_single_right]
  simp

theorem gt836_chart_gradient_eq_sum {n : ℕ} (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    gradient b y = ∑ i, fderiv ℝ b y (PiLp.single 2 i (1 : ℝ)) • PiLp.single 2 i (1 : ℝ) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (gradient b y)]
  simp [gt836_chart_gradient_apply]

end PaperFormalization.Internal

end
