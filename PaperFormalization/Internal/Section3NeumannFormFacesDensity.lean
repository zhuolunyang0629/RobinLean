module

public import PaperFormalization.Internal.Section3NeumannFormIdentity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import PaperFormalization.Internal.Section3NeumannFormFacesGeom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 3 Neumann form (face step): the slab density and its form on a vertical fibre. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

theorem section3NF_inner_vert'
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (y : Section4FlatteningE n) :
    inner ℝ (section3NFVert Q) y = (Q y).snd := by
  rw [real_inner_comm]
  exact section3NF_inner_vert Q y

/-- The slab density: Neumann form minus principal part, before integration. -/
noncomputable def section3NFFaceDensity (γ : ℝ) (h g : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (ζ w : Section4FlatteningE n → ℝ)
    (Dw : Section4FlatteningE n → Section4FlatteningE n) (z : Section4FlatteningE n) : ℝ :=
  (fderiv ℝ ζ z) (w z • section3NFDrift γ h Q ξ r z - section3NFFlux γ h g Q ξ r z) -
    (inner ℝ (-section3NFDrift γ h Q ξ r z) (Dw z) + section3NFZeroth γ h Q ξ r z * w z -
      section3NFSource γ h g Q ξ r z) * ζ z

/-- On a vertical fibre the density is `r γ⁻¹ (Φ' w + Φ ∂ₙw − Θ')`. -/
theorem section3NFFaceDensity_fibre (γ : ℝ) {r : ℝ} (hr : r ≠ 0)
    (h g : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (ζ w : Section4FlatteningE n → ℝ)
    (Dw : Section4FlatteningE n → Section4FlatteningE n) (z' : Section4FlatteningE (n - 1))
    (s : ℝ) :
    section3NFFaceDensity γ h g Q ξ r ζ w Dw (Q.symm (WithLp.toLp 2 (z', s))) =
      r * γ⁻¹ *
      ((((Real.sqrt (1 + ‖fderiv ℝ (h 0) (ξ + r • z')‖ ^ 2) +
            Real.sqrt (1 + ‖fderiv ℝ (h 1) (ξ + r • z')‖ ^ 2)) / (2 * r)) *
            ζ (Q.symm (WithLp.toLp 2 (z', s))) +
          (((s + r) / (2 * r)) * Real.sqrt (1 + ‖fderiv ℝ (h 0) (ξ + r • z')‖ ^ 2) -
            (1 - (s + r) / (2 * r)) * Real.sqrt (1 + ‖fderiv ℝ (h 1) (ξ + r • z')‖ ^ 2)) *
            (fderiv ℝ ζ (Q.symm (WithLp.toLp 2 (z', s)))) (section3NFVert Q)) *
          w (Q.symm (WithLp.toLp 2 (z', s))) +
        (((s + r) / (2 * r)) * Real.sqrt (1 + ‖fderiv ℝ (h 0) (ξ + r • z')‖ ^ 2) -
            (1 - (s + r) / (2 * r)) * Real.sqrt (1 + ‖fderiv ℝ (h 1) (ξ + r • z')‖ ^ 2)) *
          ζ (Q.symm (WithLp.toLp 2 (z', s))) * (Q (Dw (Q.symm (WithLp.toLp 2 (z', s))))).snd -
        (((Real.sqrt (1 + ‖fderiv ℝ (h 0) (ξ + r • z')‖ ^ 2) * g 0 (ξ + r • z') +
            Real.sqrt (1 + ‖fderiv ℝ (h 1) (ξ + r • z')‖ ^ 2) * g 1 (ξ + r • z')) / (2 * r)) *
            ζ (Q.symm (WithLp.toLp 2 (z', s))) +
          (((s + r) / (2 * r)) * Real.sqrt (1 + ‖fderiv ℝ (h 0) (ξ + r • z')‖ ^ 2) *
              g 0 (ξ + r • z') -
            (1 - (s + r) / (2 * r)) * Real.sqrt (1 + ‖fderiv ℝ (h 1) (ξ + r • z')‖ ^ 2) *
              g 1 (ξ + r • z')) *
            (fderiv ℝ ζ (Q.symm (WithLp.toLp 2 (z', s)))) (section3NFVert Q))) := by
  simp only [section3NFFaceDensity, section3NFDrift, section3NFFlux, section3NFZeroth,
    section3NFSource, section3NFArea, section3NFData, section3LocalChartLam,
    section3LocalChartPoint, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, map_sub, map_smul, smul_eq_mul, inner_neg_left, real_inner_smul_left,
    section3NF_inner_vert']
  field_simp
  ring

end PaperFormalization.Internal
