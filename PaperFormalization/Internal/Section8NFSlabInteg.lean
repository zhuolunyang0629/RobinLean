module

public import PaperFormalization.Internal.Section8NFBounds
public import PaperFormalization.Internal.Section8NFDensity
public import PaperFormalization.Internal.Section3NeumannFormFacesInteg
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Section 8, variable Neumann form: integrability of the variable slab integrands

Copy of `section3NF_slab_integrable` for the coefficients of `Section8NFCoeff`, with the bounds of
`Section8NFBounds` (`σ = (1 + c₂)/γ₀` in place of `γ⁻¹(1 + c₂)`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3
open PaperFormalization.Internal.A52

variable {n : ℕ}

/-- Integrability of the three slab integrands of the variable Neumann form. -/
theorem s8NF_slab_integrable {β : ℝ≥0} (hβ : 0 < β) {γ₀ Λ R c₁ c₂ κ₁ κ₂ ε r : ℝ}
    (hγ₀ : 0 < γ₀) (hr : 0 < r) (hrR : r ≤ R / 2) (hc₂ : 0 < c₂) (hκ₁ : 0 < κ₁)
    {h g Γ : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (hΓ : s8FaceBonding R γ₀ Λ Γ)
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
        (w z • s8NFDrift Γ h Q ξ r z - s8NFFlux Γ h g Q ξ r z))
        (volume.restrict (section3LocalChartSlab Q r 2)) ∧
      Integrable (fun z => (inner ℝ (-s8NFDrift Γ h Q ξ r z) (Dw z) +
          s8NFZeroth Γ h Q ξ r z * w z - s8NFSource Γ h g Q ξ r z) * ζ z)
        (volume.restrict (section3LocalChartSlab Q r 2)) := by
  set P := section3LocalChartSlab Q r 2 with hPdef
  have hPm : MeasurableSet P := (section3NF_slab_isOpen Q r).measurableSet
  have := section3NF_slab_isFiniteMeasure Q r
  -- continuity of the coefficients on `P`
  have hS0 : ContinuousOn (fun z => s8NFArea Γ h Q ξ r 0 z) P :=
    section3NF_continuousOn_of_lip (K := (c₂ / γ₀ + (1 + c₂) * Λ / γ₀ ^ 2) * r)
      fun z hz y hy => by
        rw [Real.norm_eq_abs]; exact s8NFArea_sub_le hr hc₂ hγ₀ hg hΓ Q hball hz hy 0
  have hS1 : ContinuousOn (fun z => s8NFArea Γ h Q ξ r 1 z) P :=
    section3NF_continuousOn_of_lip (K := (c₂ / γ₀ + (1 + c₂) * Λ / γ₀ ^ 2) * r)
      fun z hz y hy => by
        rw [Real.norm_eq_abs]; exact s8NFArea_sub_le hr hc₂ hγ₀ hg hΓ Q hball hz hy 1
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
  have hB : ContinuousOn (fun z => s8NFDrift Γ h Q ξ r z) P :=
    section3NF_continuousOn_of_lip fun z hz y hy => s8NFDrift_sub_le hr hc₂ hγ₀ hg hΓ Q hball hz hy
  have hF : ContinuousOn (fun z => s8NFFlux Γ h g Q ξ r z) P := by
    unfold s8NFFlux; fun_prop
  have hc : ContinuousOn (fun z => s8NFZeroth Γ h Q ξ r z) P := by
    unfold s8NFZeroth; fun_prop
  have hf : ContinuousOn (fun z => s8NFSource Γ h g Q ξ r z) P := by
    unfold s8NFSource; fun_prop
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
  have hKB := fun z (hz : z ∈ P) => s8NFDrift_norm_le hr hc₂ hγ₀ hg hΓ Q hball hz
  have hKc := fun z (hz : z ∈ P) => s8NFZeroth_abs_le hr hc₂ hγ₀ hg hΓ Q hball hz
  have hKF := fun z (hz : z ∈ P) => s8NFFlux_norm_le hr hc₂ hγ₀ hg hΓ Q hball (g := g) hz
    (hSg 0 z hz) (hSg 1 z hz)
  have hKf := fun z (hz : z ∈ P) => s8NFSource_abs_le hr hc₂ hγ₀ hg hΓ Q hball (g := g) hz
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
  · refine (((hw.norm.const_mul (r * ((1 + c₂) / γ₀))).add (integrable_const
      (r * ((1 + c₂) / γ₀) * ((section3SupNorm (Metric.ball 0 R) (g 0)).toReal +
        (section3SupNorm (Metric.ball 0 R) (g 1)).toReal)))).const_mul CD).mono' ?_ ?_
    · exact (ContinuousLinearMap.id ℝ (Section4FlatteningE n →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
        hDζ ((hw.aestronglyMeasurable.smul (hB.aestronglyMeasurable hPm)).sub
          (hF.aestronglyMeasurable hPm))
    · refine (ae_restrict_iff' hPm).2 (Filter.Eventually.of_forall fun z hz => ?_)
      calc ‖(fderiv ℝ ζ z) (w z • s8NFDrift Γ h Q ξ r z - s8NFFlux Γ h g Q ξ r z)‖
          ≤ ‖fderiv ℝ ζ z‖ * (‖w z‖ * ‖s8NFDrift Γ h Q ξ r z‖ +
              ‖s8NFFlux Γ h g Q ξ r z‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
              ((norm_sub_le _ _).trans (by rw [norm_smul])) (norm_nonneg _))
        _ ≤ CD * (r * ((1 + c₂) / γ₀) * ‖w z‖ + r * ((1 + c₂) / γ₀) *
              ((section3SupNorm (Metric.ball 0 R) (g 0)).toReal +
                (section3SupNorm (Metric.ball 0 R) (g 1)).toReal)) := by
            refine mul_le_mul (hCD z) ?_ (by positivity) hCD0
            rw [mul_comm (r * ((1 + c₂) / γ₀)) ‖w z‖]
            exact add_le_add (mul_le_mul_of_nonneg_left (hKB z hz) (norm_nonneg _)) (hKF z hz)
  · refine (((hDw.norm.const_mul (r * ((1 + c₂) / γ₀))).add (hw.norm.const_mul
      ((1 + c₂) / γ₀))).add (integrable_const ((1 + c₂) / γ₀ *
        ((section3SupNorm (Metric.ball 0 R) (g 0)).toReal +
          (section3SupNorm (Metric.ball 0 R) (g 1)).toReal)))).mul_const Cζ |>.mono' ?_ ?_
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
      · rw [norm_mul, Real.norm_eq_abs (s8NFZeroth Γ h Q ξ r z)]
        exact mul_le_mul_of_nonneg_right (hKc z hz) (norm_nonneg _)
      · rw [Real.norm_eq_abs]; exact hKf z hz

end PaperFormalization.Internal

end
