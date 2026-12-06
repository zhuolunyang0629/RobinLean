module

public import PaperFormalization.Internal.GT836DirichletStep4
public import PaperFormalization.Internal.GT836DirichletDataNorm
public import PaperFormalization.Internal.GT836DirichletCoeffChart
public import PaperFormalization.Internal.GT836DirichletDataBounds
public import PaperFormalization.Internal.GT836DirichletWeakDiff
public import PaperFormalization.Internal.GT836DirichletChartPackage
public import PaperFormalization.Internal.GT836DirichletTrace

/-! # Outer Dirichlet estimate, final assembly: the GT application in the chart

`main_gt`: `step4_gt` applied on the half ball `W*` to `V0 ∈ H¹(W*)` with the chart coefficients
`a = coeffA Ψ χ` and data `f_i = −Σ_k a_ik (∇Ê)_k`; the coefficient hypotheses (continuity, `C^β` bound `K'`,
ellipticity `λ`) and the data hypotheses (continuity, finiteness) are discharged by Step 3, and the data
norm is bounded by `dataConst · NF`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal.GT836V11

/-- Step 4 in the chart: the GT 8.36 input applied with the chart coefficients and data. -/
theorem main_gt (hGT : GT836V12.gt836_variable_statement) {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    (K : WithLp 2 (E (n - 1) × ℝ) ≃ₗᵢ[ℝ] E n)
    (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1) (lam K' : ℝ) (hlam : 0 < lam) (hK' : 0 < K')
    (H : TopologicalSpace.Opens (E n))
    (hH : (H : Set (E n)) = {x ∈ Metric.ball (0 : E n) 2 | 0 < x j})
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (b : E (n - 1) → ℝ) {s M r : ℝ}
    (hs : 0 < s) (hM : 0 < M) (hs3 : s * 3 ≤ r)
    (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r))
    (hbL : LipschitzOnWith (Real.toNNReal M) b (Metric.ball 0 r))
    (hHol : Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M)
    (hlamd : lam = 1 / ((n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n) /
      (2 * s * (M + 1) + 3 / s) ^ 2)
    (hK'd : K' = (n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n *
          (n * (2 * s * (M + 1) + 3 / s) ^ 2) +
        (n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n *
          (n * (2 * (2 * s * (M + 1) + 3 / s) *
            ((2 * s * (M + 1) + 3 / s) ^ 2 * (s * (M * s ^ (β : ℝ)))))))
    (F : E n → ℝ) {NF : ℝ} (hNF0 : 0 ≤ NF) (hFs : ∀ x, ‖gradient F x‖ ≤ NF)
    (hFh : ∀ x y, ‖gradient F x - gradient F y‖ ≤ NF * dist x y ^ (β : ℝ))
    (V0 : ↥(Sobolev.h1_subspace H)) (Ê : E n → ℝ) (hÊC : ContDiff ℝ 1 Ê)
    (hÊgrad : ∀ z ∈ closure (H : Set (E n)), gradient Ê z =
      (ContinuousLinearMap.adjoint (fderiv ℝ (chart a Q K b s M) z))
        (gradient F (chart a Q K b s M z)))
    (hz : zeroOnFlat j H (V0.val.fst : E n → ℝ))
    (hweq : ∀ φ : E n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ (H : Set (E n)) →
      (∫ z, (∑ i, ∑ k, coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k z *
        (V0.val.snd : E n → E n) z k * (fderiv ℝ φ z) (PiLp.single 2 i (1 : ℝ)))
          ∂volume.restrict (H : Set (E n))) =
      ∫ z, (∑ i, (-∑ k, coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k z *
        gradient Ê z k) * (fderiv ℝ φ z) (PiLp.single 2 i (1 : ℝ)))
          ∂volume.restrict (H : Set (E n))) :
    ∃ (V : E n → ℝ) (DV : E n → E n),
      V =ᵐ[volume.restrict (H : Set (E n))] (V0.val.fst : E n → ℝ) ∧
      ContDiffOn ℝ 1 V (H : Set (E n)) ∧
      (∀ x ∈ (H : Set (E n)), HasFDerivAt V (innerSL ℝ (DV x)) x) ∧
      (⨆ x : {x ∈ Metric.ball (0 : E n) 1 | 0 ≤ x j}, ENNReal.ofReal |V x|) +
          (⨆ i : Fin n, ⨆ x : {x ∈ Metric.ball (0 : E n) 1 | 0 ≤ x j},
            ENNReal.ofReal |DV x i|) +
          (⨆ i : Fin n, eHolderNorm β
            (fun x : {x ∈ Metric.ball (0 : E n) 1 | 0 ≤ x j} => DV x i)) ≤
        ENNReal.ofReal (step4_gt hGT n hn j β hβ0 hβ1 lam K' hlam hK').choose *
          (eLpNorm (V0.val.fst : E n → ℝ) ∞ (volume.restrict (H : Set (E n))) +
            ENNReal.ofReal (dataConst n β s M * NF)) := by
  have hH3 : (H : Set (E n)) ⊆ Metric.ball (0 : E n) 3 := fun x hx => by
    rw [hH] at hx
    exact Metric.ball_subset_ball (by norm_num) hx.1
  have hclH : closure (H : Set (E n)) ⊆ Metric.ball (0 : E n) 3 := by
    rw [hH]
    exact closure_halfBall_subset j
  have hpk := chart_package a Q K b hs hM hs3 hbC hbL
  have hAc : ∀ i k, ContinuousOn (coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k)
      (closure (H : Set (E n))) := fun i k =>
    (coeffA_continuousOn Metric.isOpen_ball (isOpen_U0 a Q r) hpk.1
      (chartInv_contDiffOn a Q K b hbC) (fun z hz => chart_mem_U0 a Q K b hs hs3 hz) i k).mono hclH
  have hKb : ∀ i k,
      (⨆ x : H, ENNReal.ofReal |coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k x|) +
        eHolderNorm β (fun x : H => coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k x) ≤
      ENNReal.ofReal K' := fun i k => by
    rw [hK'd]
    exact coeffA_chart_c0beta a Q K b β hs hM hs3 hbC hbL hHol hH3 i k
  have hell : ∀ x ∈ (H : Set (E n)), ∀ ξ : E n, lam * ‖ξ‖ ^ 2 ≤
      ∑ i : Fin n, ∑ k : Fin n,
        coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k x * ξ i * ξ k := fun x hx ξ => by
    rw [hlamd]
    exact (coeffA_chart_bounds a Q K b hs hM hs3 hbC hbL (hH3 hx)).1 ξ
  have hgc : ContinuousOn (gradient Ê) (closure (H : Set (E n))) :=
    ((InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp
      (hÊC.continuous_fderiv one_ne_zero)).continuousOn
  have hfc := data_continuousOn (coeffA (chart a Q K b s M) (chartInv a Q K b s M))
    (gradient Ê) hAc hgc
  have hD := data_chart_c0beta a Q K b β hs hM hs3 hbC hbL hHol F hNF0 hFs hFh Ê hH3
    (fun z hz => hÊgrad z (subset_closure hz))
  have h4 := (step4_gt hGT n hn j β hβ0 hβ1 lam K' hlam hK').choose_spec.2 H hH
    (coeffA (chart a Q K b s M) (chartInv a Q K b s M))
    (fun i x => -∑ k, coeffA (chart a Q K b s M) (chartInv a Q K b s M) i k x * gradient Ê x k)
    V0 hAc hKb hell hfc (hD.trans_lt ENNReal.ofReal_lt_top) hz hweq
  exact ⟨h4.choose, h4.choose_spec.choose, h4.choose_spec.choose_spec.1,
    h4.choose_spec.choose_spec.2.1, h4.choose_spec.choose_spec.2.2.1,
    h4.choose_spec.choose_spec.2.2.2.trans (mul_le_mul_right (add_le_add le_rfl hD) _)⟩

/-- Positivity of the ellipticity constant `λ = 1/(n! Lⁿ)/L²`. -/
theorem main_lam_pos (n : ℕ) {s M : ℝ} (hs : 0 < s) (hM : 0 < M) :
    0 < 1 / ((n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n) /
      (2 * s * (M + 1) + 3 / s) ^ 2 := by
  positivity

/-- Positivity of the coefficient bound `K'` (the right-hand side of `coeffA_chart_c0beta`). -/
theorem main_K'_pos {n : ℕ} (hn : 2 ≤ n) (β : ℝ≥0) {s M : ℝ} (hs : 0 < s) (hM : 0 < M) :
    0 < (n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n *
          (n * (2 * s * (M + 1) + 3 / s) ^ 2) +
        (n.factorial : ℝ) * (2 * s * (M + 1) + 3 / s) ^ n *
          (n * (2 * (2 * s * (M + 1) + 3 / s) *
            ((2 * s * (M + 1) + 3 / s) ^ 2 * (s * (M * s ^ (β : ℝ)))))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  positivity

/-- Nonnegativity of the data constant. -/
theorem main_dataConst_nonneg (n : ℕ) (β : ℝ≥0) {s M : ℝ} (hs : 0 < s) (hM : 0 < M) :
    0 ≤ dataConst n β s M := by
  unfold dataConst
  positivity

end PaperFormalization.Internal.GT836V11

end
