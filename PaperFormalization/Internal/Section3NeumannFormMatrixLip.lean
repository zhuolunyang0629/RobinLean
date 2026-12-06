module

public import PaperFormalization.Internal.Section3NeumannFormMatrix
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

/-! Section 3 Neumann form: Lipschitz bounds for `M⁻¹` and `A = μ M⁻¹ M⁻*`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

section NFMatrixLip

variable {n : ℕ}

theorem section3NF_inv_sub_abs_le {μ μ' m Lμ d : ℝ} (hm : 0 < m) (hμ : m ≤ μ) (hμ' : m ≤ μ')
    (hdμ : |μ - μ'| ≤ Lμ * d) : |μ⁻¹ - μ'⁻¹| ≤ Lμ / m ^ 2 * d := by
  have h0 : 0 < μ := hm.trans_le hμ
  have h0' : 0 < μ' := hm.trans_le hμ'
  have hrw : μ⁻¹ - μ'⁻¹ = (μ' - μ) / (μ * μ') := by field_simp
  rw [hrw, abs_div, abs_of_pos (mul_pos h0 h0'), abs_sub_comm, div_le_iff₀ (mul_pos h0 h0')]
  have hmm : m ^ 2 ≤ μ * μ' := by nlinarith
  have hLd : 0 ≤ Lμ * d := (abs_nonneg _).trans hdμ
  calc |μ - μ'| ≤ Lμ * d := hdμ
    _ = Lμ / m ^ 2 * d * m ^ 2 := by field_simp
    _ ≤ Lμ / m ^ 2 * d * (μ * μ') := by
        apply mul_le_mul_of_nonneg_left hmm
        have : 0 ≤ Lμ / m ^ 2 * d := by
          rw [div_mul_eq_mul_div]; positivity
        exact this

theorem section3NFBlockInv_sub_norm_le
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ℓ ℓ' : Section4FlatteningE (n - 1) →L[ℝ] ℝ) {μ μ' m L Lℓ Lμ d : ℝ} (hm : 0 < m)
    (hμ : m ≤ μ) (hμ' : m ≤ μ') (hℓ : ‖ℓ‖ ≤ L) (hdℓ : ‖ℓ - ℓ'‖ ≤ Lℓ * d)
    (hdμ : |μ - μ'| ≤ Lμ * d) :
    ‖section3NFBlockInv Q ℓ μ - section3NFBlockInv Q ℓ' μ'‖ ≤
      (L * Lμ / m ^ 2 + Lℓ / m + Lμ / m ^ 2) * d := by
  have h0' : 0 < μ' := hm.trans_le hμ'
  have hinv := section3NF_inv_sub_abs_le hm hμ hμ' hdμ
  have hb := section3LocalChartBlock_sub_norm_le Q (-(μ⁻¹ • ℓ)) (-(μ'⁻¹ • ℓ')) μ⁻¹ μ'⁻¹
  have hsplit : -(μ⁻¹ • ℓ) - -(μ'⁻¹ • ℓ') = -((μ⁻¹ - μ'⁻¹) • ℓ + μ'⁻¹ • (ℓ - ℓ')) := by
    ext x
    simp only [sub_apply, neg_apply,
      add_apply, smul_apply, smul_eq_mul]
    ring
  rw [hsplit, norm_neg] at hb
  have h1 : ‖(μ⁻¹ - μ'⁻¹) • ℓ‖ ≤ Lμ / m ^ 2 * d * L := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hinv hℓ (norm_nonneg _) ((abs_nonneg _).trans hinv)
  have hm' : μ'⁻¹ ≤ 1 / m := by rw [one_div]; exact inv_anti₀ hm hμ'
  have h2 : ‖μ'⁻¹ • (ℓ - ℓ')‖ ≤ 1 / m * (Lℓ * d) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0')]
    exact mul_le_mul hm' hdℓ (norm_nonneg _) (by positivity)
  have h3 := norm_add_le ((μ⁻¹ - μ'⁻¹) • ℓ) (μ'⁻¹ • (ℓ - ℓ'))
  unfold section3NFBlockInv
  calc _ ≤ ‖(μ⁻¹ - μ'⁻¹) • ℓ + μ'⁻¹ • (ℓ - ℓ')‖ + |μ⁻¹ - μ'⁻¹| := hb
    _ ≤ Lμ / m ^ 2 * d * L + 1 / m * (Lℓ * d) + Lμ / m ^ 2 * d := by linarith
    _ = (L * Lμ / m ^ 2 + Lℓ / m + Lμ / m ^ 2) * d := by ring

theorem section3NFMatA_sub_norm_le
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ℓ ℓ' : Section4FlatteningE (n - 1) →L[ℝ] ℝ) {μ μ' m m' L Lℓ Lμ d : ℝ} (hm : 0 < m)
    (hμ : m ≤ μ) (hμ' : m ≤ μ') (hμ'' : μ' ≤ m') (hℓ : ‖ℓ‖ ≤ L) (hℓ' : ‖ℓ'‖ ≤ L)
    (hdℓ : ‖ℓ - ℓ'‖ ≤ Lℓ * d) (hdμ : |μ - μ'| ≤ Lμ * d) :
    ‖section3NFMatA Q ℓ μ - section3NFMatA Q ℓ' μ'‖ ≤
      (Lμ * (1 + L / m + 1 / m) ^ 2 +
        2 * m' * (1 + L / m + 1 / m) * (L * Lμ / m ^ 2 + Lℓ / m + Lμ / m ^ 2)) * d := by
  have h0' : 0 < μ' := hm.trans_le hμ'
  set X := section3NFBlockInv Q ℓ μ
  set X' := section3NFBlockInv Q ℓ' μ'
  set mi := 1 + L / m + 1 / m
  set Li := L * Lμ / m ^ 2 + Lℓ / m + Lμ / m ^ 2
  have hX : ‖X‖ ≤ mi := section3NFBlockInv_norm_le Q ℓ hm hμ hℓ
  have hX' : ‖X'‖ ≤ mi := section3NFBlockInv_norm_le Q ℓ' hm hμ' hℓ'
  have hXX : ‖X - X'‖ ≤ Li * d := section3NFBlockInv_sub_norm_le Q ℓ ℓ' hm hμ hμ' hℓ hdℓ hdμ
  have hadj : ∀ Y : Section4FlatteningE n →L[ℝ] Section4FlatteningE n,
      ‖ContinuousLinearMap.adjoint Y‖ = ‖Y‖ := fun Y => LinearIsometryEquiv.norm_map _ _
  have hsplit : section3NFMatA Q ℓ μ - section3NFMatA Q ℓ' μ' =
      (μ - μ') • X.comp (ContinuousLinearMap.adjoint X) +
        μ' • ((X - X').comp (ContinuousLinearMap.adjoint X) +
          X'.comp (ContinuousLinearMap.adjoint (X - X'))) := by
    simp only [section3NFMatA, map_sub, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_sub, sub_smul, smul_add, smul_sub, X, X']
    abel
  have hmi : 0 ≤ mi := (norm_nonneg _).trans hX
  have hd1 : ‖X.comp (ContinuousLinearMap.adjoint X)‖ ≤ mi * mi := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [hadj]; exact mul_le_mul hX hX (norm_nonneg _) hmi
  have hd2 : ‖(X - X').comp (ContinuousLinearMap.adjoint X)‖ ≤ Li * d * mi := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [hadj]; exact mul_le_mul hXX hX (norm_nonneg _) ((norm_nonneg _).trans hXX)
  have hd3 : ‖X'.comp (ContinuousLinearMap.adjoint (X - X'))‖ ≤ mi * (Li * d) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [hadj]; exact mul_le_mul hX' hXX (norm_nonneg _) hmi
  have hLd : 0 ≤ Li * d := (norm_nonneg _).trans hXX
  have hμd : 0 ≤ Lμ * d := (abs_nonneg _).trans hdμ
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0']
  have h4 := norm_add_le ((X - X').comp (ContinuousLinearMap.adjoint X))
    (X'.comp (ContinuousLinearMap.adjoint (X - X')))
  have e1 : |μ - μ'| * ‖X.comp (ContinuousLinearMap.adjoint X)‖ ≤ Lμ * d * (mi * mi) :=
    mul_le_mul hdμ hd1 (norm_nonneg _) hμd
  have e2 : μ' * ‖(X - X').comp (ContinuousLinearMap.adjoint X) +
      X'.comp (ContinuousLinearMap.adjoint (X - X'))‖ ≤ m' * (Li * d * mi + mi * (Li * d)) :=
    mul_le_mul hμ'' (h4.trans (add_le_add hd2 hd3)) (norm_nonneg _) (h0'.le.trans hμ'')
  calc _ ≤ Lμ * d * (mi * mi) + m' * (Li * d * mi + mi * (Li * d)) := add_le_add e1 e2
    _ = (Lμ * mi ^ 2 + 2 * m' * mi * Li) * d := by ring

end NFMatrixLip

end PaperFormalization.Internal
