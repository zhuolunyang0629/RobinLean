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
public import PaperFormalization.Internal.Section3NeumannFormFacesMeas
public import PaperFormalization.Internal.NormCharacterization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 3 Neumann form, face step: integrability of the slab integrands. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

theorem section3NF_slab_isFiniteMeasure
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) (r : ℝ) :
    IsFiniteMeasure (volume.restrict (section3LocalChartSlab Q r 2)) := by
  have hm := section4_fibreChart_measurePreserving Q 2 r
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) 2)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  change IsFiniteMeasure (volume.restrict {y | ‖(Q y).fst‖ < 2 ∧ |(Q y).snd| < r})
  rw [← hm.map_eq]
  infer_instance

/-- Integrability of the three slab integrands of the Neumann form. -/
theorem section3NF_slab_integrable {β : ℝ≥0} (hβ : 0 < β) {γ R c₁ c₂ κ₁ κ₂ ε r : ℝ}
    (hγ : 0 < γ) (hr : 0 < r) (hrR : r ≤ R / 2) (hc₂ : 0 < c₂) (hκ₁ : 0 < κ₁)
    {h g : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (hgH : ∀ i, section3HolderNorm β (Metric.ball 0 R) (g i) < (∞ : ℝ≥0∞))
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (hsix : ∀ t ∈ Metric.ball ξ (2 * r), ‖t‖ ≤ 6 * r)
    (htwo : ∀ t ∈ Metric.ball ξ (2 * r),
      κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2)
    {ζ : Section4FlatteningE n → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (w : Section4FlatteningE n → ℝ) (Dw : Section4FlatteningE n → Section4FlatteningE n)
    (hw : Integrable w (volume.restrict (section3LocalChartSlab Q r 2)))
    (hDw : Integrable Dw (volume.restrict (section3LocalChartSlab Q r 2))) :
    Integrable (fun z => (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z)))
        (volume.restrict (section3LocalChartSlab Q r 2)) ∧
      Integrable (fun z => (fderiv ℝ ζ z)
        (w z • section3NFDrift γ h Q ξ r z - section3NFFlux γ h g Q ξ r z))
        (volume.restrict (section3LocalChartSlab Q r 2)) ∧
      Integrable (fun z => (inner ℝ (-section3NFDrift γ h Q ξ r z) (Dw z) +
          section3NFZeroth γ h Q ξ r z * w z - section3NFSource γ h g Q ξ r z) * ζ z)
        (volume.restrict (section3LocalChartSlab Q r 2)) := by
  set P := section3LocalChartSlab Q r 2 with hPdef
  have hPm : MeasurableSet P := (section3NF_slab_isOpen Q r).measurableSet
  haveI := section3NF_slab_isFiniteMeasure Q r
  -- continuity of the coefficients on `P`
  have hS0 : ContinuousOn (fun z => section3NFArea h Q ξ r 0 z) P :=
    section3NF_continuousOn_of_lip (K := c₂ * r) fun z hz y hy => by
      rw [Real.norm_eq_abs]; exact section3NFArea_sub_le hr hc₂ hg Q hball hz hy 0
  have hS1 : ContinuousOn (fun z => section3NFArea h Q ξ r 1 z) P :=
    section3NF_continuousOn_of_lip (K := c₂ * r) fun z hz y hy => by
      rw [Real.norm_eq_abs]; exact section3NFArea_sub_le hr hc₂ hg Q hball hz hy 1
  have hgc : ∀ i, ContinuousOn (g i) (Metric.ball 0 R) := fun i =>
    section3NF_continuousOn_of_holderNorm β hβ _ _ (hgH i)
  have hpt : Continuous (fun z => section3LocalChartPoint Q ξ r z) := by
    unfold section3LocalChartPoint; fun_prop
  have hH0 : ContinuousOn (fun z => section3NFData g Q ξ r 0 z) P :=
    (hgc 0).comp hpt.continuousOn fun z hz => hball (section3LocalChartPoint_mem hr Q ξ hz)
  have hH1 : ContinuousOn (fun z => section3NFData g Q ξ r 1 z) P :=
    (hgc 1).comp hpt.continuousOn fun z hz => hball (section3LocalChartPoint_mem hr Q ξ hz)
  have hlam : ContinuousOn (fun z => section3LocalChartLam Q r z) P := by
    unfold section3LocalChartLam; fun_prop
  have hA : ContinuousOn (fun z => section3NFCoeffA ε h Q ξ r z) P :=
    section3NF_continuousOn_of_lip fun z hz y hy =>
      (section3NFCoeffA_props hr hrR hc₂ hκ₁ hg Q hball hsix htwo).2 z hz y hy
  have hB : ContinuousOn (fun z => section3NFDrift γ h Q ξ r z) P :=
    section3NF_continuousOn_of_lip (K := γ⁻¹ * (1 + c₂ + c₂ * r ^ 2)) fun z hz y hy => by
      rw [mul_assoc]; exact section3NFDrift_sub_le hr hγ hc₂ hg Q hball hz hy
  have hF : ContinuousOn (fun z => section3NFFlux γ h g Q ξ r z) P := by
    unfold section3NFFlux; fun_prop
  have hc : ContinuousOn (fun z => section3NFZeroth γ h Q ξ r z) P := by
    unfold section3NFZeroth; fun_prop
  have hf : ContinuousOn (fun z => section3NFSource γ h g Q ξ r z) P := by
    unfold section3NFSource; fun_prop
  -- bounds
  obtain ⟨Cζ, hCζ⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  obtain ⟨CD, hCD⟩ := (hζ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hζc.fderiv (𝕜 := ℝ))
  have hCD0 : 0 ≤ CD := (norm_nonneg _).trans (hCD 0)
  have hCζ0 : 0 ≤ Cζ := (norm_nonneg _).trans (hCζ 0)
  have hfin : ∀ i, section3SupNorm (Metric.ball 0 R) (g i) ≠ ⊤ := fun i =>
    ((section3HolderNorm_lt_top_iff β _ _).1 (hgH i)).1.ne
  have hSg : ∀ i, ∀ z ∈ P, |section3NFData g Q ξ r i z| ≤
      (section3SupNorm (Metric.ball 0 R) (g i)).toReal := fun i z hz =>
    section3NF_supNorm_toReal _ _ (hfin i) _ (hball (section3LocalChartPoint_mem hr Q ξ hz))
  have hKA := fun z (hz : z ∈ P) =>
    ((section3NFCoeffA_props hr hrR hc₂ hκ₁ hg Q hball hsix htwo).1 z hz).1
  have hKB := fun z (hz : z ∈ P) => section3NFDrift_norm_le hr hγ hc₂ hg Q hball (γ := γ) hz
  have hKc := fun z (hz : z ∈ P) => section3NFZeroth_abs_le hr hγ hc₂ hg Q hball (γ := γ) hz
  have hKF := fun z (hz : z ∈ P) => section3NFFlux_norm_le hr hγ hc₂ hg Q hball (g := g) hz
    (hSg 0 z hz) (hSg 1 z hz)
  have hKf := fun z (hz : z ∈ P) => section3NFSource_abs_le hr hγ hc₂ hg Q hball (g := g) hz
    (hSg 0 z hz) (hSg 1 z hz)
  have hDζ := (hζ.continuous_fderiv one_ne_zero).aestronglyMeasurable
    (μ := volume.restrict P)
  refine ⟨?_, ?_, ?_⟩
  · refine (hDw.norm.const_mul (CD * (κ₂ / 2 * (1 + 3 * c₂ / (κ₁ / 2) + 1 / (κ₁ / 2)) ^ 2))).mono'
      ?_ ?_
    · exact (ContinuousLinearMap.id ℝ (Section4FlatteningE n →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
        hDζ ((ContinuousLinearMap.id ℝ (Section4FlatteningE n →L[ℝ] Section4FlatteningE n)
          ).aestronglyMeasurable_comp₂ (hA.aestronglyMeasurable hPm) hDw.aestronglyMeasurable)
    · refine (ae_restrict_iff' hPm).2 (Filter.Eventually.of_forall fun z hz => ?_)
      calc ‖(fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z))‖
          ≤ ‖fderiv ℝ ζ z‖ * (‖section3NFCoeffA ε h Q ξ r z‖ * ‖Dw z‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ CD * ((κ₂ / 2 * (1 + 3 * c₂ / (κ₁ / 2) + 1 / (κ₁ / 2)) ^ 2) * ‖Dw z‖) :=
            mul_le_mul (hCD z) (mul_le_mul_of_nonneg_right (hKA z hz) (norm_nonneg _))
              (by positivity) hCD0
        _ = _ := by ring
  · refine (((hw.norm.const_mul (γ⁻¹ * (r * (1 + c₂)))).add (integrable_const
      (γ⁻¹ * (r * (1 + c₂) * ((section3SupNorm (Metric.ball 0 R) (g 0)).toReal +
        (section3SupNorm (Metric.ball 0 R) (g 1)).toReal))))).const_mul CD).mono' ?_ ?_
    · exact (ContinuousLinearMap.id ℝ (Section4FlatteningE n →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
        hDζ ((hw.aestronglyMeasurable.smul (hB.aestronglyMeasurable hPm)).sub
          (hF.aestronglyMeasurable hPm))
    · refine (ae_restrict_iff' hPm).2 (Filter.Eventually.of_forall fun z hz => ?_)
      calc ‖(fderiv ℝ ζ z) (w z • section3NFDrift γ h Q ξ r z - section3NFFlux γ h g Q ξ r z)‖
          ≤ ‖fderiv ℝ ζ z‖ * (‖w z‖ * ‖section3NFDrift γ h Q ξ r z‖ +
              ‖section3NFFlux γ h g Q ξ r z‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
              ((norm_sub_le _ _).trans (by rw [norm_smul])) (norm_nonneg _))
        _ ≤ CD * (γ⁻¹ * (r * (1 + c₂)) * ‖w z‖ + γ⁻¹ * (r * (1 + c₂) *
              ((section3SupNorm (Metric.ball 0 R) (g 0)).toReal +
                (section3SupNorm (Metric.ball 0 R) (g 1)).toReal))) := by
            refine mul_le_mul (hCD z) ?_ (by positivity) hCD0
            rw [mul_comm (γ⁻¹ * (r * (1 + c₂)))]
            exact add_le_add (mul_le_mul_of_nonneg_left (hKB z hz) (norm_nonneg _)) (hKF z hz)
  · refine (((hDw.norm.const_mul (γ⁻¹ * (r * (1 + c₂)))).add (hw.norm.const_mul
      (γ⁻¹ * (1 + c₂)))).add (integrable_const (γ⁻¹ * ((1 + c₂) *
        ((section3SupNorm (Metric.ball 0 R) (g 0)).toReal +
          (section3SupNorm (Metric.ball 0 R) (g 1)).toReal))))).mul_const Cζ |>.mono' ?_ ?_
    · exact (((((hB.aestronglyMeasurable hPm).neg.inner hDw.aestronglyMeasurable).add
        ((hc.aestronglyMeasurable hPm).mul hw.aestronglyMeasurable)).sub
          (hf.aestronglyMeasurable hPm)).mul hζ.continuous.aestronglyMeasurable)
    · refine (ae_restrict_iff' hPm).2 (Filter.Eventually.of_forall fun z hz => ?_)
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (hCζ z) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right ?_ hCζ0)
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · refine (norm_inner_le_norm _ _).trans ?_
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_right (hKB z hz) (norm_nonneg _)
      · rw [norm_mul, Real.norm_eq_abs (section3NFZeroth γ h Q ξ r z)]
        exact mul_le_mul_of_nonneg_right (hKc z hz) (norm_nonneg _)
      · rw [Real.norm_eq_abs]; exact hKf z hz

end PaperFormalization.Internal
