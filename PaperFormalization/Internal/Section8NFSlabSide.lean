module

public import PaperFormalization.Internal.Section8NFSlabInteg
public import PaperFormalization.Internal.Section3NeumannFormFacesSlab

/-! # Section 8, variable Neumann form: the slab side of the variable face step

Variable-coefficient copy of `section3NF_slab_side`: Fubini over the slab
and the variable per-fibre identity `s8NF_fibre_identity` (γ := 1, areas `ŝᵢ/Γ̂ᵢ`; `haveI` → `have`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3
open PaperFormalization.Internal.A52

variable {n : ℕ}

/-- Slab side: the variable Neumann form minus its principal part equals `r` times the sum of the
rescaled face integrals of the weighted data `Γ⁻¹g`, `Γ⁻¹τ`. -/
theorem s8NF_slab_side {β : ℝ≥0} (hβ : 0 < β) {γ₀ Λ R c₁ c₂ κ₁ κ₂ ε r : ℝ}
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
    (hF0 : Integrable (section3NFFaceTerm h (s8NFWeighted Γ g) (s8NFWeighted Γ τ) Q ξ r ζ 0)
      (volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) 2)))
    (hF1 : Integrable (section3NFFaceTerm h (s8NFWeighted Γ g) (s8NFWeighted Γ τ) Q ξ r ζ 1)
      (volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) 2))) :
    (∫ z in section3LocalChartSlab Q r 2, (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z) +
        w z • s8NFDrift Γ h Q ξ r z - s8NFFlux Γ h g Q ξ r z)) -
      (∫ z in section3LocalChartSlab Q r 2, (inner ℝ (-s8NFDrift Γ h Q ξ r z) (Dw z) +
        s8NFZeroth Γ h Q ξ r z * w z - s8NFSource Γ h g Q ξ r z) * ζ z) -
      (∫ z in section3LocalChartSlab Q r 2,
        (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z))) =
    r * ((∫ z' in Metric.ball 0 2, section3NFFaceTerm h (s8NFWeighted Γ g) (s8NFWeighted Γ τ) Q ξ r ζ 0 z') +
      ∫ z' in Metric.ball 0 2, section3NFFaceTerm h (s8NFWeighted Γ g) (s8NFWeighted Γ τ) Q ξ r ζ 1 z') := by
  have := section3NF_slab_isFiniteMeasure Q r
  have hwL1 : Integrable w (volume.restrict (section3LocalChartSlab Q r 2)) :=
    hw.integrable (by norm_num)
  have hDwL1 : Integrable Dw (volume.restrict (section3LocalChartSlab Q r 2)) :=
    hDw.integrable (by norm_num)
  obtain ⟨hIX, hIY, hIZ⟩ := s8NF_slab_integrable hβ hγ₀ hr hrR hc₂ hκ₁ hg hΓ hgH Q hball
    hsix htwo hζ hζc w Dw hwL1 hDwL1
  have hdwInt : Integrable (fun z => (Q (Dw z)).snd)
      (volume.restrict (section3LocalChartSlab Q r 2)) := by
    refine ((innerSL ℝ (section3NFVert Q)).integrable_comp hDwL1).congr
      (Filter.Eventually.of_forall fun z => ?_)
    simp only [innerSL_apply_apply, section3NF_inner_vert']
  obtain ⟨-, hdwFib⟩ := section3NF_slab_fubini Q r _ hdwInt
  have hDens : Integrable (s8NFFaceDensity Γ h g Q ξ r ζ w Dw)
      (volume.restrict (section3LocalChartSlab Q r 2)) := hIY.sub hIZ
  obtain ⟨hFub0, -⟩ := section3NF_slab_fubini Q r _ hDens
  have hFub : (∫ z in section3LocalChartSlab Q r 2, s8NFFaceDensity Γ h g Q ξ r ζ w Dw z) =
      ∫ z' in Metric.ball (0 : Section4FlatteningE (n - 1)) 2, ∫ s in Ioo (-r) r,
        s8NFFaceDensity Γ h g Q ξ r ζ w Dw (Q.symm (WithLp.toLp 2 (z', s))) := hFub0
  have hfib : ∀ᵐ z' ∂volume.restrict (Metric.ball (0 : Section4FlatteningE (n - 1)) 2),
      (∫ s in Ioo (-r) r,
        s8NFFaceDensity Γ h g Q ξ r ζ w Dw (Q.symm (WithLp.toLp 2 (z', s)))) =
      r * ∑ i : Fin 2, section3NFFaceTerm h (s8NFWeighted Γ g) (s8NFWeighted Γ τ) Q ξ r ζ i z' := by
    filter_upwards [hEnd, hdwFib] with z' hz' hdz'
    obtain ⟨W', hWae, hWc, hWftc, hW0, hW1⟩ := hz'
    exact s8NF_fibre_identity hr Γ h g τ Q ξ hζ w Dw z' W' hWae hWc hWftc hW0 hW1 hdz'
  have hsplit : (∫ z in section3LocalChartSlab Q r 2, (fderiv ℝ ζ z)
        (section3NFCoeffA ε h Q ξ r z (Dw z) +
          w z • s8NFDrift Γ h Q ξ r z - s8NFFlux Γ h g Q ξ r z)) =
      (∫ z in section3LocalChartSlab Q r 2,
        (fderiv ℝ ζ z) (section3NFCoeffA ε h Q ξ r z (Dw z))) +
        ∫ z in section3LocalChartSlab Q r 2, (fderiv ℝ ζ z) (w z • s8NFDrift Γ h Q ξ r z -
          s8NFFlux Γ h g Q ξ r z) := by
    rw [← integral_add hIX hIY]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [add_sub_assoc, map_add]
  have hYZ : (∫ z in section3LocalChartSlab Q r 2, s8NFFaceDensity Γ h g Q ξ r ζ w Dw z) =
      (∫ z in section3LocalChartSlab Q r 2, (fderiv ℝ ζ z) (w z • s8NFDrift Γ h Q ξ r z -
          s8NFFlux Γ h g Q ξ r z)) -
        ∫ z in section3LocalChartSlab Q r 2, (inner ℝ (-s8NFDrift Γ h Q ξ r z) (Dw z) +
          s8NFZeroth Γ h Q ξ r z * w z - s8NFSource Γ h g Q ξ r z) * ζ z :=
    integral_sub hIY hIZ
  have hfib' : (∫ z' in Metric.ball (0 : Section4FlatteningE (n - 1)) 2,
      ∫ s in Ioo (-r) r,
        s8NFFaceDensity Γ h g Q ξ r ζ w Dw (Q.symm (WithLp.toLp 2 (z', s)))) =
      r * ((∫ z' in Metric.ball 0 2, section3NFFaceTerm h (s8NFWeighted Γ g) (s8NFWeighted Γ τ) Q ξ r ζ 0 z') +
        ∫ z' in Metric.ball 0 2, section3NFFaceTerm h (s8NFWeighted Γ g) (s8NFWeighted Γ τ) Q ξ r ζ 1 z') := by
    rw [integral_congr_ae hfib, integral_const_mul, ← integral_add hF0 hF1]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
    simp only [Fin.sum_univ_two]
  rw [hsplit, ← hfib', ← hFub, hYZ]
  ring

end PaperFormalization.Internal

end
