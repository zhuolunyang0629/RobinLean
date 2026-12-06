module

public import PaperFormalization.Internal.Section3NeumannFormCoeff
public import PaperFormalization.Internal.Section3NeumannFormMatrix
public import PaperFormalization.Internal.Section3NeumannFormBounds
public import PaperFormalization.Internal.Section3LocalChartMaps
public import PaperFormalization.Internal.Section3LocalChartDeriv
public import PaperFormalization.Internal.Section3LocalChartBounds
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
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

/-! Section 3 Neumann form, bulk term: the volume term of the Robin identity in the chart. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

section NFBulk

open MeasureTheory PaperFormalization.Section3

variable {n : ℕ}

/-- Bulk algebra. If `Lψ ∘ (r M) = Lζ` with `M = block(ℓ, μ)`, then for every `g`
`Lψ g · (rⁿ μ) = r^(n-2) · Lζ (A ((r M)* g))`, `A = μ M⁻¹ M⁻*`. -/
theorem section3NF_bulk_integrand
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ℓ : Section4FlatteningE (n - 1) →L[ℝ] ℝ) {μ r : ℝ} (hμ : μ ≠ 0)
    (hn : 2 ≤ n) (Lψ Lζ : Section4FlatteningE n →L[ℝ] ℝ)
    (hchain : Lψ.comp (r • section3LocalChartBlock Q ℓ μ) = Lζ)
    (g : Section4FlatteningE n) :
    Lψ g * (r ^ n * μ) = r ^ (n - 2) *
      Lζ (section3NFMatA Q ℓ μ
        (ContinuousLinearMap.adjoint (r • section3LocalChartBlock Q ℓ μ) g)) := by
  have hMMi : (section3LocalChartBlock Q ℓ μ).comp (section3NFBlockInv Q ℓ μ) =
      ContinuousLinearMap.id ℝ (Section4FlatteningE n) :=
    section3NFBlock_comp_inv Q ℓ hμ
  have hadj : ContinuousLinearMap.adjoint (section3NFBlockInv Q ℓ μ)
      (ContinuousLinearMap.adjoint (section3LocalChartBlock Q ℓ μ) g) = g := by
    have h1 : (ContinuousLinearMap.adjoint (section3NFBlockInv Q ℓ μ)).comp
        (ContinuousLinearMap.adjoint (section3LocalChartBlock Q ℓ μ)) =
        ContinuousLinearMap.id ℝ (Section4FlatteningE n) := by
      rw [← ContinuousLinearMap.adjoint_comp, hMMi, ContinuousLinearMap.adjoint_id]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun T => T g) h1
  have hsm : ContinuousLinearMap.adjoint (r • section3LocalChartBlock Q ℓ μ) =
      r • ContinuousLinearMap.adjoint (section3LocalChartBlock Q ℓ μ) := by
    rw [map_smulₛₗ, conj_trivial]
  have hA : section3NFMatA Q ℓ μ
      (ContinuousLinearMap.adjoint (r • section3LocalChartBlock Q ℓ μ) g) =
      (μ * r) • section3NFBlockInv Q ℓ μ g := by
    rw [hsm, smul_apply, section3NFMatA, smul_apply,
      ContinuousLinearMap.comp_apply, map_smul, map_smul, hadj, smul_smul]
  have hMg : section3LocalChartBlock Q ℓ μ (section3NFBlockInv Q ℓ μ g) = g := by
    have := congrArg (fun T => T g) hMMi
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using this
  have hζ : Lζ (section3NFBlockInv Q ℓ μ g) = r * Lψ g := by
    rw [← hchain, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
      smul_eq_mul, hMg]
  rw [hA, map_smul, smul_eq_mul, hζ]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 - 2 = k by omega, pow_add]
  ring

end NFBulk

section NFBulkChange

open MeasureTheory PaperFormalization.Section3

variable {n : ℕ}

/-- Bulk term. Change of variables `x = Ψ z` in the volume term of the Robin identity:
for a test `ψ` with `ψ ∘ Ψ = ζ` on the slab, `∫_G Dψ(U) = r^(n-2) ∫_P Dζ(A (DΨ)* (U ∘ Ψ))`. -/
theorem section3NF_bulk_change (hn : 2 ≤ n) {R c₁ c₂ κ₁ κ₂ ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hκ₁ : 0 < κ₁)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (hthick : ∀ t ∈ Metric.ball ξ (2 * r),
      κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2)
    (G : Set (Section4FlatteningE n))
    (hbij : Set.BijOn (section3LocalChartMap ε h a Q ξ r) (section3LocalChartSlab Q r 2) G)
    (ψ ζ : Section4FlatteningE n → ℝ)
    (hψ : ∀ z ∈ section3LocalChartSlab Q r 2,
      DifferentiableAt ℝ ψ (section3LocalChartMap ε h a Q ξ r z))
    (hζψ : ∀ z ∈ section3LocalChartSlab Q r 2, ψ (section3LocalChartMap ε h a Q ξ r z) = ζ z)
    (U : Section4FlatteningE n → Section4FlatteningE n) :
    ∫ x in G, fderiv ℝ ψ x (U x) = r ^ (n - 2) *
      ∫ z in section3LocalChartSlab Q r 2, fderiv ℝ ζ z (section3NFCoeffA ε h Q ξ r z
        (ContinuousLinearMap.adjoint (fderiv ℝ (section3LocalChartMap ε h a Q ξ r) z)
          (U (section3LocalChartMap ε h a Q ξ r z)))) := by
  have hPo : IsOpen (section3LocalChartSlab Q r 2) := section3NF_slab_isOpen Q r
  have hderiv : ∀ z ∈ section3LocalChartSlab Q r 2,
      HasFDerivAt (section3LocalChartMap ε h a Q ξ r) (r • section3LocalChartBlock Q (section3LocalChartEll h Q ξ r z)
        (section3LocalChartMu ε h Q ξ r z)) z :=
    fun z hz => section3LocalChartMap_hasFDerivAt hn hε hr hR hc₁ hc₂ hg a Q hball hz
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume hPo.measurableSet
    (fun z hz => (hderiv z hz).hasFDerivWithinAt) hbij.injOn (fun x => fderiv ℝ ψ x (U x))
  rw [hbij.image_eq] at hcov
  rw [hcov, ← integral_const_mul]
  refine setIntegral_congr_fun hPo.measurableSet fun z hz => ?_
  have hμ := section3LocalChartMu_bounds hr Q hthick hz
  have hμ0 : 0 < section3LocalChartMu ε h Q ξ r z := by linarith [hμ.1]
  have hfd : fderiv ℝ (section3LocalChartMap ε h a Q ξ r) z = r • section3LocalChartBlock Q (section3LocalChartEll h Q ξ r z)
      (section3LocalChartMu ε h Q ξ r z) := (hderiv z hz).fderiv
  have hdet : |(r • section3LocalChartBlock Q (section3LocalChartEll h Q ξ r z)
      (section3LocalChartMu ε h Q ξ r z)).det| = r ^ n * section3LocalChartMu ε h Q ξ r z := by
    have := section3LocalChartMap_det hn hε hr hR hc₁ hc₂ hg a Q hball hz
    rw [hfd] at this
    rw [ContinuousLinearMap.det, this, abs_of_pos (by positivity)]
  have hchain : (fderiv ℝ ψ ((section3LocalChartMap ε h a Q ξ r) z)).comp (r • section3LocalChartBlock Q
      (section3LocalChartEll h Q ξ r z) (section3LocalChartMu ε h Q ξ r z)) = fderiv ℝ ζ z := by
    have hev : (ψ ∘ (section3LocalChartMap ε h a Q ξ r)) =ᶠ[nhds z] ζ :=
      Filter.eventually_of_mem (hPo.mem_nhds hz) fun y hy => hζψ y hy
    rw [← hev.fderiv_eq, fderiv_comp z (hψ z hz) (hderiv z hz).differentiableAt, hfd]
  rw [hdet, smul_eq_mul, mul_comm (r ^ n * section3LocalChartMu ε h Q ξ r z),
    section3NF_bulk_integrand Q _ hμ0.ne' hn _ _ hchain, hfd]
  rfl

end NFBulkChange

end PaperFormalization.Internal
