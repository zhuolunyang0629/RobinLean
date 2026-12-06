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
public import PaperFormalization.Internal.Section3NeumannFormFacesFibre
public import PaperFormalization.Internal.Section3NeumannFormFacesInteg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 3 Neumann form (face step): the slab side (Fubini and the per-fibre identity). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

variable {n : ℕ}

/-- Slab side: the Neumann form minus its principal part equals `r γ⁻¹` times the sum of the
rescaled face integrals (Fubini over the slab and the per-fibre identity). -/
theorem section3NF_slab_side {β : ℝ≥0} (hβ : 0 < β) {γ R c₁ c₂ κ₁ κ₂ ε r : ℝ}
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
    (τ : Fin 2 → Section4FlatteningE (n - 1) → ℝ)
    (hw : MemLp w 2 (volume.restrict (section3LocalChartSlab Q r 2)))
    (hDw : MemLp Dw 2 (volume.restrict (section3LocalChartSlab Q r 2)))
    (hEnd : ∀ᵐ z' ∂volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) 2),
      ∃ W : ℝ → ℝ,
        W =ᵐ[volume.restrict (Ioo (-r) r)] (fun s => w (Q.symm (WithLp.toLp 2 (z', s)))) ∧
        ContinuousOn W (Icc (-r) r) ∧
        (∀ z₁ ∈ Icc (-r) r, ∀ z₂ ∈ Icc (-r) r,
          W z₂ - W z₁ = ∫ s in z₁..z₂, (Q (Dw (Q.symm (WithLp.toLp 2 (z', s))))).snd) ∧
        W r = τ 0 (ξ + r • z') ∧ W (-r) = τ 1 (ξ + r • z'))
    (hF0 : Integrable (section3NFFaceTerm h g τ Q ξ r ζ 0)
      (volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) 2)))
    (hF1 : Integrable (section3NFFaceTerm h g τ Q ξ r ζ 1)
      (volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) 2))) :
    (∫ z in section3LocalChartSlab Q r 2, (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z) +
        w z • section3NFDrift γ h Q ξ r z - section3NFFlux γ h g Q ξ r z)) -
      (∫ z in section3LocalChartSlab Q r 2, (inner ℝ (-section3NFDrift γ h Q ξ r z) (Dw z) +
        section3NFZeroth γ h Q ξ r z * w z - section3NFSource γ h g Q ξ r z) * ζ z) -
      (∫ z in section3LocalChartSlab Q r 2,
        (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z))) =
    r * γ⁻¹ * ((∫ z' in Metric.ball 0 2, section3NFFaceTerm h g τ Q ξ r ζ 0 z') +
      ∫ z' in Metric.ball 0 2, section3NFFaceTerm h g τ Q ξ r ζ 1 z') := by
  haveI := section3NF_slab_isFiniteMeasure Q r
  have hwL1 : Integrable w (volume.restrict (section3LocalChartSlab Q r 2)) :=
    hw.integrable (by norm_num)
  have hDwL1 : Integrable Dw (volume.restrict (section3LocalChartSlab Q r 2)) :=
    hDw.integrable (by norm_num)
  obtain ⟨hIX, hIY, hIZ⟩ := section3NF_slab_integrable hβ hγ hr hrR hc₂ hκ₁ hg hgH Q hball
    hsix htwo hζ hζc w Dw hwL1 hDwL1
  have hdwInt : Integrable (fun z => (Q (Dw z)).snd)
      (volume.restrict (section3LocalChartSlab Q r 2)) := by
    refine ((innerSL ℝ (section3NFVert Q)).integrable_comp hDwL1).congr
      (Filter.Eventually.of_forall fun z => ?_)
    simp only [innerSL_apply_apply, section3NF_inner_vert']
  obtain ⟨-, hdwFib⟩ := section3NF_slab_fubini Q r _ hdwInt
  have hDens : Integrable (section3NFFaceDensity γ h g Q ξ r ζ w Dw)
      (volume.restrict (section3LocalChartSlab Q r 2)) := hIY.sub hIZ
  obtain ⟨hFub0, -⟩ := section3NF_slab_fubini Q r _ hDens
  have hFub : (∫ z in section3LocalChartSlab Q r 2, section3NFFaceDensity γ h g Q ξ r ζ w Dw z) =
      ∫ z' in Metric.ball (0 : Section4FlatteningE (n - 1)) 2, ∫ s in Ioo (-r) r,
        section3NFFaceDensity γ h g Q ξ r ζ w Dw (Q.symm (WithLp.toLp 2 (z', s))) := hFub0
  have hfib : ∀ᵐ z' ∂volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) 2),
      (∫ s in Ioo (-r) r,
        section3NFFaceDensity γ h g Q ξ r ζ w Dw (Q.symm (WithLp.toLp 2 (z', s)))) =
      r * γ⁻¹ * ∑ i : Fin 2, section3NFFaceTerm h g τ Q ξ r ζ i z' := by
    filter_upwards [hEnd, hdwFib] with z' hz' hdz'
    obtain ⟨W', hWae, hWc, hWftc, hW0, hW1⟩ := hz'
    exact section3NF_fibre_identity hr h g τ Q ξ hζ w Dw z' W' hWae hWc hWftc hW0 hW1 hdz'
  have hsplit : (∫ z in section3LocalChartSlab Q r 2, (fderiv ℝ ζ z)
        (section3NFCoeffA ε h Q ξ r z (Dw z) +
          w z • section3NFDrift γ h Q ξ r z - section3NFFlux γ h g Q ξ r z)) =
      (∫ z in section3LocalChartSlab Q r 2,
        (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z))) +
        ∫ z in section3LocalChartSlab Q r 2, (fderiv ℝ ζ z) (w z • section3NFDrift γ h Q ξ r z -
          section3NFFlux γ h g Q ξ r z) := by
    rw [← integral_add hIX hIY]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [add_sub_assoc, map_add]
  have hYZ : (∫ z in section3LocalChartSlab Q r 2, section3NFFaceDensity γ h g Q ξ r ζ w Dw z) =
      (∫ z in section3LocalChartSlab Q r 2, (fderiv ℝ ζ z) (w z • section3NFDrift γ h Q ξ r z -
          section3NFFlux γ h g Q ξ r z)) -
        ∫ z in section3LocalChartSlab Q r 2, (inner ℝ (-section3NFDrift γ h Q ξ r z) (Dw z) +
          section3NFZeroth γ h Q ξ r z * w z - section3NFSource γ h g Q ξ r z) * ζ z :=
    integral_sub hIY hIZ
  have hfib' : (∫ z' in Metric.ball (0 : Section4FlatteningE (n - 1)) 2,
      ∫ s in Ioo (-r) r,
        section3NFFaceDensity γ h g Q ξ r ζ w Dw (Q.symm (WithLp.toLp 2 (z', s)))) =
      r * γ⁻¹ * ((∫ z' in Metric.ball 0 2, section3NFFaceTerm h g τ Q ξ r ζ 0 z') +
        ∫ z' in Metric.ball 0 2, section3NFFaceTerm h g τ Q ξ r ζ 1 z') := by
    rw [integral_congr_ae hfib, integral_const_mul, ← integral_add hF0 hF1]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
    simp only [Fin.sum_univ_two]
  rw [hsplit, ← hfib', ← hFub, hYZ]
  ring

end PaperFormalization.Internal
