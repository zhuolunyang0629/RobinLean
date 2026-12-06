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
public import PaperFormalization.Internal.Section3FlatteningC1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 3 Neumann form, face step: chart geometry — the vertical unit vector, the vertical
chain rule for the pulled-back gradient, the chart inverse on the faces, fibre derivatives. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

theorem section3NF_inner_vert
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (y : Section4FlatteningE n) :
    inner ℝ y (section3NFVert Q) = (Q y).snd := by
  rw [section3NFVert, ← Q.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    WithLp.prod_inner_apply]
  simp

theorem section3NF_diag_vert
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) (α β : ℝ) :
    section3LocalChartDiag Q α β (section3NFVert Q) = β • section3NFVert Q := by
  apply section3LocalChart_eq_of_chart Q
  · rw [section3LocalChartDiag_apply, map_smul]
    simp [section3NFVert]
  · rw [section3LocalChartDiag_apply, map_smul]
    simp [section3NFVert]

/-- Vertical component of the pulled-back gradient: `(Q Dw).snd = (ε/r) (Q DV(T z)).snd`. -/
theorem section3NF_vertical_chain (hn : 2 ≤ n) {R c₁ c₂ ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (U : Section4FlatteningE n → Section4FlatteningE n)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2) :
    (Q (ContinuousLinearMap.adjoint (fderiv ℝ (section3LocalChartMap ε h a Q ξ r) z)
        (U (section3LocalChartMap ε h a Q ξ r z)))).snd =
      (ε / r) * (Q (ContinuousLinearMap.adjoint
        (fderiv ℝ (section4FlatteningMap ε (h 0) (h 1) a Q) (section3LocalChartT Q ξ r ε z))
        (U (section4FlatteningMap ε (h 0) (h 1) a Q (section3LocalChartT Q ξ r ε z))))).snd := by
  have hP1 := section3_flattening_c1 n hn ε R c₁ c₂ hε hR hc₁ hc₂ (h 0) (h 1)
    (section3LocalChart_geom_pair hg) a Q
  obtain ⟨hY, -⟩ := section3LocalChartT_mem Q hr hε hball hz
  have hXdiff : DifferentiableAt ℝ (section4FlatteningMap ε (h 0) (h 1) a Q)
      (section3LocalChartT Q ξ r ε z) :=
    (hP1.1.contDiffAt ((section4FlatteningY_isOpen Q).mem_nhds hY)).differentiableAt
      one_ne_zero
  have hcomp := hXdiff.hasFDerivAt.comp z (section3LocalChartT_hasFDerivAt Q ξ r ε z)
  have hfd : fderiv ℝ (section3LocalChartMap ε h a Q ξ r) z =
      (fderiv ℝ (section4FlatteningMap ε (h 0) (h 1) a Q) (section3LocalChartT Q ξ r ε z)).comp
        (section3LocalChartDiag Q r (ε / r)) := hcomp.fderiv
  rw [hfd, ContinuousLinearMap.adjoint_comp]
  set v := ContinuousLinearMap.adjoint
    (fderiv ℝ (section4FlatteningMap ε (h 0) (h 1) a Q) (section3LocalChartT Q ξ r ε z))
    (U (section3LocalChartMap ε h a Q ξ r z))
  rw [← section3NF_inner_vert, ← section3NF_inner_vert, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.adjoint_inner_left, section3NF_diag_vert,
    inner_smul_right]
  rfl

/-- The local chart inverse of a face point. -/
theorem section3NF_chartInv_face {R c₁ c₂ ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (hc₁ : 0 < c₁) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (ξ : Section4FlatteningE (n - 1)) (i : Fin 2) {t : Section4FlatteningE (n - 1)}
    (ht : t ∈ Metric.ball 0 R) :
    section3LocalChartInv ε h a Q ξ r
        (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) =
      Q.symm (WithLp.toLp 2 (r⁻¹ • (t - ξ), if i = 0 then r else -r)) := by
  have hδ : 0 < section4FlatteningDelta ε (h 0) (h 1) t := by
    have := hg.2.1 t ht
    have : 0 ≤ c₁ * ‖t‖ ^ 2 := by positivity
    unfold section4FlatteningDelta; linarith
  apply section3LocalChart_eq_of_chart Q
  · simp [section3LocalChartInv, section3LocalChartTinv, section4FlatteningInv]
  · simp only [section3LocalChartInv, section3LocalChartTinv_chart, section4FlatteningInv,
      add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_snd,
      WithLp.toLp_fst]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      rw [show ε / 2 + h 0 t + ε / 2 - h 1 t = section4FlatteningDelta ε (h 0) (h 1) t by
        unfold section4FlatteningDelta; ring, div_self hδ.ne']
      field_simp
      ring
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      rw [show -ε / 2 + h 1 t + ε / 2 - h 1 t = 0 by ring, zero_div]
      field_simp
      ring

theorem section3NF_fibre_hasDerivAt
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ζ : Section4FlatteningE n → ℝ} (hζ : ContDiff ℝ 1 ζ) (z' : Section4FlatteningE (n - 1))
    (s : ℝ) :
    HasDerivAt (fun σ => ζ (Q.symm (WithLp.toLp 2 (z', σ))))
      ((fderiv ℝ ζ (Q.symm (WithLp.toLp 2 (z', s)))) (section3NFVert Q)) s := by
  have hline : (fun σ : ℝ => Q.symm (WithLp.toLp 2 (z', σ))) =
      fun σ => Q.symm (WithLp.toLp 2 (z', 0)) + σ • section3NFVert Q := by
    funext σ
    apply section3LocalChart_eq_of_chart Q <;> simp [section3NFVert]
  have hpath : HasDerivAt (fun σ : ℝ => Q.symm (WithLp.toLp 2 (z', σ))) (section3NFVert Q) s := by
    rw [hline]
    simpa using ((hasDerivAt_id s).smul_const (section3NFVert Q)).const_add
      (Q.symm (WithLp.toLp 2 (z', 0)))
  exact ((hζ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s hpath

end PaperFormalization.Internal
