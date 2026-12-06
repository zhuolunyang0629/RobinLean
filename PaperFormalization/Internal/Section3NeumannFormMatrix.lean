module

public import PaperFormalization.Internal.Section3LocalChartBlock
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

/-! Section 3 Neumann form: the block operator `M = block(ℓ, μ)` (`M = r⁻¹ DΨ`), its inverse and
the conormal matrix `A = μ M⁻¹ M⁻*`; norm and coercivity bounds. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

section NFMatrix

variable {n : ℕ}

theorem section3NF_block_comp
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ℓ ℓ' : Section4FlatteningE (n - 1) →L[ℝ] ℝ) (μ μ' : ℝ) :
    (section3LocalChartBlock Q ℓ μ).comp (section3LocalChartBlock Q ℓ' μ') =
      section3LocalChartBlock Q (ℓ + μ • ℓ') (μ * μ') := by
  ext1 v
  apply section3LocalChart_eq_of_chart Q
  · simp [section3LocalChartBlock_apply]
  · simp only [ContinuousLinearMap.comp_apply, section3LocalChartBlock_apply,
      add_apply, smul_apply, smul_eq_mul,
      WithLp.toLp_fst, WithLp.toLp_snd]
    ring

theorem section3NF_block_zero_one
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    section3LocalChartBlock Q 0 1 = ContinuousLinearMap.id ℝ (Section4FlatteningE n) := by
  ext1 v
  apply section3LocalChart_eq_of_chart Q
  · simp [section3LocalChartBlock_apply]
  · simp [section3LocalChartBlock_apply]

/-- The inverse of the block operator `block(ℓ, μ)` (for `μ ≠ 0`). -/
noncomputable def section3NFBlockInv
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ℓ : Section4FlatteningE (n - 1) →L[ℝ] ℝ) (μ : ℝ) :
    Section4FlatteningE n →L[ℝ] Section4FlatteningE n :=
  section3LocalChartBlock Q (-(μ⁻¹ • ℓ)) μ⁻¹

theorem section3NFBlockInv_comp
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ℓ : Section4FlatteningE (n - 1) →L[ℝ] ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    (section3NFBlockInv Q ℓ μ).comp (section3LocalChartBlock Q ℓ μ) =
      ContinuousLinearMap.id ℝ (Section4FlatteningE n) := by
  rw [section3NFBlockInv, section3NF_block_comp, ← section3NF_block_zero_one Q]
  congr 1
  · rw [neg_add_cancel]
  · exact inv_mul_cancel₀ hμ

theorem section3NFBlock_comp_inv
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ℓ : Section4FlatteningE (n - 1) →L[ℝ] ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    (section3LocalChartBlock Q ℓ μ).comp (section3NFBlockInv Q ℓ μ) =
      ContinuousLinearMap.id ℝ (Section4FlatteningE n) := by
  rw [section3NFBlockInv, section3NF_block_comp, ← section3NF_block_zero_one Q]
  congr 1
  · rw [smul_neg, smul_smul, mul_inv_cancel₀ hμ, one_smul, add_neg_cancel]
  · exact mul_inv_cancel₀ hμ

/-- The conormal matrix `A = μ · M⁻¹ M⁻*` of the block operator `M = block(ℓ, μ)`. -/
noncomputable def section3NFMatA
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ℓ : Section4FlatteningE (n - 1) →L[ℝ] ℝ) (μ : ℝ) :
    Section4FlatteningE n →L[ℝ] Section4FlatteningE n :=
  μ • (section3NFBlockInv Q ℓ μ).comp (ContinuousLinearMap.adjoint (section3NFBlockInv Q ℓ μ))

theorem section3NFBlockInv_norm_le
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ℓ : Section4FlatteningE (n - 1) →L[ℝ] ℝ) {μ m L : ℝ} (hm : 0 < m) (hμ : m ≤ μ)
    (hℓ : ‖ℓ‖ ≤ L) :
    ‖section3NFBlockInv Q ℓ μ‖ ≤ 1 + L / m + 1 / m := by
  have hμ0 : 0 < μ := hm.trans_le hμ
  have hinv : μ⁻¹ ≤ 1 / m := by rw [one_div]; exact inv_anti₀ hm hμ
  have h1 := section3LocalChartBlock_norm_le Q (-(μ⁻¹ • ℓ)) μ⁻¹
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hμ0)] at h1
  have hL : 0 ≤ L := (norm_nonneg _).trans hℓ
  have h2 : μ⁻¹ * ‖ℓ‖ ≤ L / m := by
    calc μ⁻¹ * ‖ℓ‖ ≤ (1 / m) * L :=
          mul_le_mul hinv hℓ (norm_nonneg _) (by positivity)
      _ = L / m := by ring
  unfold section3NFBlockInv
  linarith

theorem section3NFMatA_norm_le
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ℓ : Section4FlatteningE (n - 1) →L[ℝ] ℝ) {μ m m' L : ℝ} (hm : 0 < m) (hμ : m ≤ μ)
    (hμ' : μ ≤ m') (hℓ : ‖ℓ‖ ≤ L) :
    ‖section3NFMatA Q ℓ μ‖ ≤ m' * (1 + L / m + 1 / m) ^ 2 := by
  have hμ0 : 0 < μ := hm.trans_le hμ
  have hi := section3NFBlockInv_norm_le Q ℓ hm hμ hℓ
  have hadj : ‖ContinuousLinearMap.adjoint (section3NFBlockInv Q ℓ μ)‖ =
      ‖section3NFBlockInv Q ℓ μ‖ := LinearIsometryEquiv.norm_map _ _
  have hc := ContinuousLinearMap.opNorm_comp_le (section3NFBlockInv Q ℓ μ)
    (ContinuousLinearMap.adjoint (section3NFBlockInv Q ℓ μ))
  rw [hadj] at hc
  have h0 := norm_nonneg (section3NFBlockInv Q ℓ μ)
  rw [section3NFMatA, norm_smul, Real.norm_eq_abs, abs_of_pos hμ0]
  calc μ * ‖(section3NFBlockInv Q ℓ μ).comp
          (ContinuousLinearMap.adjoint (section3NFBlockInv Q ℓ μ))‖
        ≤ μ * (‖section3NFBlockInv Q ℓ μ‖ * ‖section3NFBlockInv Q ℓ μ‖) :=
        mul_le_mul_of_nonneg_left hc hμ0.le
    _ ≤ m' * ((1 + L / m + 1 / m) * (1 + L / m + 1 / m)) :=
        mul_le_mul hμ' (mul_le_mul hi hi h0 (h0.trans hi)) (by positivity) (hμ0.le.trans hμ')
    _ = m' * (1 + L / m + 1 / m) ^ 2 := by ring

theorem section3NFMatA_coercive
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ℓ : Section4FlatteningE (n - 1) →L[ℝ] ℝ) {μ m m' L : ℝ} (hm : 0 < m) (hμ : m ≤ μ)
    (hμ' : μ ≤ m') (hℓ : ‖ℓ‖ ≤ L) (v : Section4FlatteningE n) :
    m / (1 + L + m') ^ 2 * ‖v‖ ^ 2 ≤ ⟪section3NFMatA Q ℓ μ v, v⟫_ℝ := by
  have hμ0 : 0 < μ := hm.trans_le hμ
  have hA : ⟪section3NFMatA Q ℓ μ v, v⟫_ℝ =
      μ * ‖ContinuousLinearMap.adjoint (section3NFBlockInv Q ℓ μ) v‖ ^ 2 := by
    rw [section3NFMatA, smul_apply, ContinuousLinearMap.comp_apply,
      real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  have hv : v = ContinuousLinearMap.adjoint (section3LocalChartBlock Q ℓ μ)
      (ContinuousLinearMap.adjoint (section3NFBlockInv Q ℓ μ) v) := by
    have hcomp : (ContinuousLinearMap.adjoint (section3LocalChartBlock Q ℓ μ)).comp
        (ContinuousLinearMap.adjoint (section3NFBlockInv Q ℓ μ)) =
        ContinuousLinearMap.id ℝ (Section4FlatteningE n) := by
      rw [← ContinuousLinearMap.adjoint_comp, section3NFBlockInv_comp Q ℓ hμ0.ne',
        ContinuousLinearMap.adjoint_id]
    have := congrArg (fun T => T v) hcomp
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using this.symm
  have hL : 0 ≤ L := (norm_nonneg _).trans hℓ
  have hMn : ‖section3LocalChartBlock Q ℓ μ‖ ≤ 1 + L + m' := by
    have h1 := section3LocalChartBlock_norm_le Q ℓ μ
    rw [abs_of_pos hμ0] at h1
    linarith
  have hvn : ‖v‖ ≤ (1 + L + m') *
      ‖ContinuousLinearMap.adjoint (section3NFBlockInv Q ℓ μ) v‖ := by
    calc ‖v‖ = ‖ContinuousLinearMap.adjoint (section3LocalChartBlock Q ℓ μ)
          (ContinuousLinearMap.adjoint (section3NFBlockInv Q ℓ μ) v)‖ := by rw [← hv]
      _ ≤ ‖ContinuousLinearMap.adjoint (section3LocalChartBlock Q ℓ μ)‖ *
          ‖ContinuousLinearMap.adjoint (section3NFBlockInv Q ℓ μ) v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖section3LocalChartBlock Q ℓ μ‖ *
          ‖ContinuousLinearMap.adjoint (section3NFBlockInv Q ℓ μ) v‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ (1 + L + m') * ‖ContinuousLinearMap.adjoint (section3NFBlockInv Q ℓ μ) v‖ :=
          mul_le_mul_of_nonneg_right hMn (norm_nonneg _)
  rw [hA]
  set y := ‖ContinuousLinearMap.adjoint (section3NFBlockInv Q ℓ μ) v‖ with hy
  have hsq : ‖v‖ ^ 2 ≤ (1 + L + m') ^ 2 * y ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg v) hvn 2
    rwa [mul_pow] at this
  have hpos : 0 < (1 + L + m') ^ 2 := pow_pos (by linarith [hm.trans_le (hμ.trans hμ')]) 2
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  have h1 : m * ‖v‖ ^ 2 ≤ m * ((1 + L + m') ^ 2 * y ^ 2) := mul_le_mul_of_nonneg_left hsq hm.le
  have h2 : m * ((1 + L + m') ^ 2 * y ^ 2) ≤ μ * ((1 + L + m') ^ 2 * y ^ 2) :=
    mul_le_mul_of_nonneg_right hμ (by positivity)
  nlinarith

end NFMatrix

end PaperFormalization.Internal
