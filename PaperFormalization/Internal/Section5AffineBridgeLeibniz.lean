module

public import PaperFormalization.Internal.Section5AffineBridgeShear
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

/-!
# Leibniz rule for the slab integral

`t ↦ ∫_{lo t}^{hi t} P(t,s) ds` is differentiable with the usual boundary terms.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal Interval

namespace PaperFormalization.Internal

section Leibniz

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

theorem section5AffineBridge_slab_hasFDerivAt
    {P : H × ℝ → ℝ} {lo hi : H → ℝ} {t₀ : H} {N : Set H} {M C : ℝ}
    (hP : ContDiff ℝ 1 P) (hN : N ∈ 𝓝 t₀)
    (hlo : ∀ t ∈ N, DifferentiableAt ℝ lo t) (hhi : ∀ t ∈ N, DifferentiableAt ℝ hi t)
    (hM : ∀ t ∈ N, |lo t| ≤ M ∧ |hi t| ≤ M)
    (hbd : ∀ t ∈ N, ∀ s : ℝ, |s| ≤ M → |P (t, s)| ≤ C ∧ ‖fderiv ℝ P (t, s)‖ ≤ C)
    (hL : ∀ t ∈ N, ‖fderiv ℝ lo t‖ ≤ C ∧ ‖fderiv ℝ hi t‖ ≤ C) :
    ∃ L : H →L[ℝ] ℝ,
      HasFDerivAt (fun t => ∫ s in lo t..hi t, P (t, s)) L t₀ ∧
      ∀ b, L b = (∫ s in lo t₀..hi t₀, fderiv ℝ P (t₀, s) (b, 0)) +
        P (t₀, hi t₀) * fderiv ℝ hi t₀ b - P (t₀, lo t₀) * fderiv ℝ lo t₀ b := by
  have hPd : Differentiable ℝ P := hP.differentiable one_ne_zero
  have hPc : Continuous P := hP.continuous
  have hDc : Continuous (fderiv ℝ P) := hP.continuous_fderiv one_ne_zero
  have ht₀ : t₀ ∈ N := mem_of_mem_nhds hN
  have hC : 0 ≤ C := (norm_nonneg _).trans (hL t₀ ht₀).1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM t₀ ht₀).1
  let x : H → ℝ → ℝ := fun t θ => (hi t - lo t) * θ + lo t
  let G : H → ℝ → ℝ := fun t θ => (hi t - lo t) * P (t, x t θ)
  let X' : H → ℝ → H →L[ℝ] ℝ := fun t θ => θ • (fderiv ℝ hi t - fderiv ℝ lo t) + fderiv ℝ lo t
  let G' : H → ℝ → H →L[ℝ] ℝ := fun t θ =>
    (hi t - lo t) • ((fderiv ℝ P (t, x t θ)).comp ((ContinuousLinearMap.id ℝ H).prod (X' t θ))) +
      P (t, x t θ) • (fderiv ℝ hi t - fderiv ℝ lo t)
  have hFG : (fun t => ∫ s in lo t..hi t, P (t, s)) = fun t => ∫ θ in (0 : ℝ)..1, G t θ := by
    funext t
    have := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
      (f := fun s : ℝ => P (t, s)) (hi t - lo t) (lo t)
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at this
    rw [← this, ← intervalIntegral.integral_const_mul]
  have hdiff : ∀ t ∈ N, ∀ θ : ℝ, HasFDerivAt (fun t => G t θ) (G' t θ) t := by
    intro t ht θ
    have hlo' := (hlo t ht).hasFDerivAt
    have hhi' := (hhi t ht).hasFDerivAt
    have hδ := hhi'.sub hlo'
    have hx : HasFDerivAt (fun t => x t θ) (X' t θ) t :=
      (hδ.mul_const θ).add hlo'
    have hpair : HasFDerivAt (fun t => (t, x t θ))
        ((ContinuousLinearMap.id ℝ H).prod (X' t θ)) t :=
      (hasFDerivAt_id t).prodMk hx
    have hPc' := (hPd (t, x t θ)).hasFDerivAt.comp t hpair
    exact hδ.mul hPc'
  have hxb : ∀ t ∈ N, ∀ θ ∈ Icc (0 : ℝ) 1, |x t θ| ≤ M := by
    intro t ht θ hθ
    have h1 := abs_le.mp (hM t ht).1
    have h2 := abs_le.mp (hM t ht).2
    obtain ⟨hθ0, hθ1⟩ := hθ
    simp only [x]
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hθ0 (sub_nonneg.mpr hθ1), mul_nonneg hθ0 (by linarith : 0 ≤ hi t + M),
      mul_nonneg (sub_nonneg.mpr hθ1) (by linarith : 0 ≤ lo t + M),
      mul_nonneg hθ0 (by linarith : 0 ≤ M - hi t), mul_nonneg (sub_nonneg.mpr hθ1) (by linarith : 0 ≤ M - lo t)]
  let K : ℝ := 2 * M * C * (1 + 3 * C) + C * (2 * C)
  have hbound : ∀ t ∈ N, ∀ θ ∈ Icc (0 : ℝ) 1, ‖G' t θ‖ ≤ K := by
    intro t ht θ hθ
    obtain ⟨hlt, hht⟩ := hL t ht
    obtain ⟨hPb, hDb⟩ := hbd t ht (x t θ) (hxb t ht θ hθ)
    have hδn : ‖fderiv ℝ hi t - fderiv ℝ lo t‖ ≤ 2 * C := by
      calc _ ≤ ‖fderiv ℝ hi t‖ + ‖fderiv ℝ lo t‖ := norm_sub_le _ _
        _ ≤ 2 * C := by linarith
    have hXn : ‖X' t θ‖ ≤ 3 * C := by
      calc ‖X' t θ‖ ≤ ‖θ • (fderiv ℝ hi t - fderiv ℝ lo t)‖ + ‖fderiv ℝ lo t‖ := norm_add_le _ _
        _ ≤ |θ| * ‖fderiv ℝ hi t - fderiv ℝ lo t‖ + C := by
          rw [norm_smul, Real.norm_eq_abs]; linarith
        _ ≤ 3 * C := by
          rw [abs_of_nonneg hθ.1]
          nlinarith [hθ.2, norm_nonneg (fderiv ℝ hi t - fderiv ℝ lo t)]
    have hPn : ‖(ContinuousLinearMap.id ℝ H).prod (X' t θ)‖ ≤ 1 + 3 * C := by
      rw [ContinuousLinearMap.opNorm_prod]
      have : ‖(ContinuousLinearMap.id ℝ H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have h2 : ‖((ContinuousLinearMap.id ℝ H), X' t θ)‖ ≤ max 1 (3 * C) :=
        max_le_max this hXn |>.trans' (by simp [Prod.norm_def])
      exact h2.trans (max_le (by linarith) (by linarith))
    have hcomp : ‖(fderiv ℝ P (t, x t θ)).comp ((ContinuousLinearMap.id ℝ H).prod (X' t θ))‖ ≤
        C * (1 + 3 * C) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hDb hPn (norm_nonneg _) hC)
    have hδ : |hi t - lo t| ≤ 2 * M := by
      have h1 := abs_le.mp (hM t ht).1
      have h2 := abs_le.mp (hM t ht).2
      rw [abs_le]; constructor <;> linarith
    calc ‖G' t θ‖ ≤ ‖(hi t - lo t) • ((fderiv ℝ P (t, x t θ)).comp
          ((ContinuousLinearMap.id ℝ H).prod (X' t θ)))‖ +
          ‖P (t, x t θ) • (fderiv ℝ hi t - fderiv ℝ lo t)‖ := norm_add_le _ _
      _ ≤ 2 * M * (C * (1 + 3 * C)) + C * (2 * C) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
      _ = K := by simp only [K]; ring
  have hx0 : Continuous (x t₀) := by simp only [x]; fun_prop
  have hcontG' : Continuous (G' t₀) := by
    refine continuous_clm_apply.mpr fun b => ?_
    have h1 : Continuous fun θ => fderiv ℝ P (t₀, x t₀ θ) (b, X' t₀ θ b) := by
      have : Continuous fun θ => ((b, X' t₀ θ b) : H × ℝ) := by
        refine continuous_const.prodMk ?_
        simp only [X', ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
        fun_prop
      exact (hDc.comp (continuous_const.prodMk hx0)).clm_apply this
    have h2 : Continuous fun θ => P (t₀, x t₀ θ) := hPc.comp (continuous_const.prodMk hx0)
    simp only [G', ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    exact (continuous_const.mul h1).add (h2.mul continuous_const)
  have hInt : IntervalIntegrable (G' t₀) volume 0 1 := hcontG'.intervalIntegrable _ _
  have hGc : ∀ t, Continuous (G t) := fun t => by
    simp only [G, x]
    exact continuous_const.mul (hPc.comp (continuous_const.prodMk (by fun_prop)))
  have hmain := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (a := 0) (b := 1) (F := G) (F' := G') (x₀ := t₀) (bound := fun _ => K) (μ := volume) hN
    (Filter.Eventually.of_forall fun t => (hGc t).aestronglyMeasurable)
    ((hGc t₀).intervalIntegrable _ _) hcontG'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ hθ t ht => by
      rw [Set.uIoc_of_le zero_le_one] at hθ
      exact hbound t ht θ (Set.Ioc_subset_Icc_self hθ))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ t ht => hdiff t ht θ)
  refine ⟨∫ θ in (0 : ℝ)..1, G' t₀ θ, by rw [hFG]; exact hmain, fun b => ?_⟩
  rw [ContinuousLinearMap.intervalIntegral_apply hInt]
  rw [← section5AffineBridge_shear_eval hP t₀ b (lo t₀) (hi t₀) (fderiv ℝ lo t₀ b)
    (fderiv ℝ hi t₀ b)]
  congr 1

end Leibniz

end PaperFormalization.Internal
