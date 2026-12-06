module

public import PaperFormalization.Internal.Section3NeumannFormMatrix
public import PaperFormalization.Internal.Section3NeumannFormScalar
public import PaperFormalization.Internal.Section3NeumannFormData
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Internal.Section3LocalChartBlock
public import PaperFormalization.Internal.Section3LocalChartDeriv
public import PaperFormalization.Internal.Section3LocalChartGraph
public import PaperFormalization.Internal.Section3AffineGeometry
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! Section 3 Neumann form: the coefficients `A, B, c, F, f` and the
bounds of the area factors and rescaled data. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

section NFCoeff

open PaperFormalization.Section3

variable {n : ℕ}

/-- The vertical unit vector `eₙ = Q⁻¹(0, 1)` of the base slab. -/
noncomputable def section3NFVert
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    Section4FlatteningE n :=
  Q.symm (WithLp.toLp 2 (0, 1))

theorem section3NFVert_norm
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    ‖section3NFVert Q‖ = 1 := by
  rw [section3NFVert, LinearIsometryEquiv.norm_map, WithLp.prod_norm_eq_of_L2]
  simp

/-- The rescaled area factor `ŝᵢ(z) = √(1 + ‖Dhᵢ(ξ + r z')‖²)`. -/
noncomputable def section3NFArea (h : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (i : Fin 2) (z : Section4FlatteningE n) : ℝ :=
  Real.sqrt (1 + ‖fderiv ℝ (h i) (section3LocalChartPoint Q ξ r z)‖ ^ 2)

/-- The rescaled datum `ĝᵢ(z) = gᵢ(ξ + r z')`. -/
noncomputable def section3NFData (g : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (i : Fin 2) (z : Section4FlatteningE n) : ℝ :=
  g i (section3LocalChartPoint Q ξ r z)

/-- The principal coefficient `A = det M · M⁻¹ M⁻*`, `M = r⁻¹ DΨ`. -/
noncomputable def section3NFCoeffA (ε : ℝ) (h : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (z : Section4FlatteningE n) :
    Section4FlatteningE n →L[ℝ] Section4FlatteningE n :=
  section3NFMatA Q (section3LocalChartEll h Q ξ r z) (section3LocalChartMu ε h Q ξ r z)

/-- The drift `B = r γ⁻¹ (χ₀ ŝ₀ - χ₁ ŝ₁) eₙ` (`χ₀ = (zₙ + r)/(2r)`, `χ₁ = 1 - χ₀`); `b = -B`. -/
noncomputable def section3NFDrift (γ : ℝ) (h : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (z : Section4FlatteningE n) :
    Section4FlatteningE n :=
  (r * γ⁻¹ * (section3LocalChartLam Q r z * section3NFArea h Q ξ r 0 z -
    (1 - section3LocalChartLam Q r z) * section3NFArea h Q ξ r 1 z)) • section3NFVert Q

/-- The zeroth-order coefficient `c = -γ⁻¹ (ŝ₀ + ŝ₁)/2`. -/
noncomputable def section3NFZeroth (γ : ℝ) (h : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (z : Section4FlatteningE n) : ℝ :=
  -(γ⁻¹ * (section3NFArea h Q ξ r 0 z + section3NFArea h Q ξ r 1 z) / 2)

/-- The flux datum `F = r γ⁻¹ (χ₀ ŝ₀ ĝ₀ - χ₁ ŝ₁ ĝ₁) eₙ`. -/
noncomputable def section3NFFlux (γ : ℝ) (h g : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (z : Section4FlatteningE n) :
    Section4FlatteningE n :=
  (r * γ⁻¹ * (section3LocalChartLam Q r z * section3NFArea h Q ξ r 0 z *
      section3NFData g Q ξ r 0 z -
    (1 - section3LocalChartLam Q r z) * section3NFArea h Q ξ r 1 z *
      section3NFData g Q ξ r 1 z)) • section3NFVert Q

/-- The source `f = -γ⁻¹ (ŝ₀ ĝ₀ + ŝ₁ ĝ₁)/2`. -/
noncomputable def section3NFSource (γ : ℝ) (h g : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (z : Section4FlatteningE n) : ℝ :=
  -(γ⁻¹ * (section3NFArea h Q ξ r 0 z * section3NFData g Q ξ r 0 z +
    section3NFArea h Q ξ r 1 z * section3NFData g Q ξ r 1 z) / 2)

theorem section3NFArea_bounds {R c₁ c₂ r : ℝ} (hr : 0 < r) (hc₂ : 0 < c₂)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2) (i : Fin 2) :
    0 ≤ section3NFArea h Q ξ r i z ∧ section3NFArea h Q ξ r i z ≤ 1 + c₂ := by
  have hp := hball (section3LocalChartPoint_mem hr Q ξ hz)
  have hD := section3_graph_deriv_norm_le hg hc₂ i hp
  have h0 := norm_nonneg (fderiv ℝ (h i) (section3LocalChartPoint Q ξ r z))
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [section3NFArea]
  calc Real.sqrt (1 + ‖fderiv ℝ (h i) (section3LocalChartPoint Q ξ r z)‖ ^ 2)
        ≤ Real.sqrt ((1 + c₂) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = 1 + c₂ := Real.sqrt_sq (by linarith)

theorem section3NFArea_sub_le {R c₁ c₂ r : ℝ} (hr : 0 < r) (hc₂ : 0 < c₂)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z y : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2)
    (hy : y ∈ section3LocalChartSlab Q r 2) (i : Fin 2) :
    |section3NFArea h Q ξ r i z - section3NFArea h Q ξ r i y| ≤ c₂ * r * ‖z - y‖ := by
  have hpz := hball (section3LocalChartPoint_mem hr Q ξ hz)
  have hpy := hball (section3LocalChartPoint_mem hr Q ξ hy)
  refine (section3NF_sqrt_sub_le _ _).trans ?_
  calc |‖fderiv ℝ (h i) (section3LocalChartPoint Q ξ r z)‖ -
        ‖fderiv ℝ (h i) (section3LocalChartPoint Q ξ r y)‖|
        ≤ ‖fderiv ℝ (h i) (section3LocalChartPoint Q ξ r z) -
          fderiv ℝ (h i) (section3LocalChartPoint Q ξ r y)‖ := abs_norm_sub_norm_le _ _
    _ ≤ c₂ * ‖section3LocalChartPoint Q ξ r z - section3LocalChartPoint Q ξ r y‖ :=
        section3LocalChart_deriv_lip hg hc₂ i hpz hpy
    _ ≤ c₂ * (r * ‖z - y‖) := mul_le_mul_of_nonneg_left
        (section3LocalChartPoint_sub_norm_le hr Q ξ z y) hc₂.le
    _ = c₂ * r * ‖z - y‖ := by ring

theorem section3NFData_abs_le (g : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (i : Fin 2)
    (hfin : section3SupNorm (Metric.ball 0 2) (fun z' => g i (ξ + r • z')) ≠ ⊤)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2) :
    |section3NFData g Q ξ r i z| ≤
      (section3SupNorm (Metric.ball 0 2) (fun z' => g i (ξ + r • z'))).toReal :=
  section3NF_supNorm_toReal _ (fun z' => g i (ξ + r • z')) hfin (Q z).fst
    (mem_ball_zero_iff.2 hz.1)

theorem section3NFData_sub_le (β : ℝ≥0) (g : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (r : ℝ) (i : Fin 2)
    (hfin : section3HolderSeminorm β (Metric.ball 0 2) (fun z' => g i (ξ + r • z')) ≠ ⊤)
    {z y : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2)
    (hy : y ∈ section3LocalChartSlab Q r 2) :
    |section3NFData g Q ξ r i z - section3NFData g Q ξ r i y| ≤
      (section3HolderSeminorm β (Metric.ball 0 2) (fun z' => g i (ξ + r • z'))).toReal *
        ‖z - y‖ ^ (β : ℝ) := by
  have h := section3NF_holder_toReal β _ (fun z' => g i (ξ + r • z')) hfin (Q z).fst
    (mem_ball_zero_iff.2 hz.1) (Q y).fst (mem_ball_zero_iff.2 hy.1)
  have hle : ‖(Q z).fst - (Q y).fst‖ ≤ ‖z - y‖ := by
    have := (section3LocalChart_chart_norm_le Q (z - y)).1
    simpa only [map_sub, WithLp.sub_fst] using this
  refine h.trans (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
  exact Real.rpow_le_rpow (norm_nonneg _) hle (NNReal.coe_nonneg β)

end NFCoeff

end PaperFormalization.Internal
