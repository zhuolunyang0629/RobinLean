module

public import PaperFormalization.Internal.Section5UHStatementsA3B
public import PaperFormalization.Internal.Section4DimensionalReductionAssemblyIntegrability
public import PaperFormalization.Internal.Section4DimensionalReductionAssemblyG1
public import PaperFormalization.Internal.Section4DimensionalReductionIntegrabilityFacts
public import PaperFormalization.Internal.GapDomainBoundary
public import PaperFormalization.Internal.Section4FibreWeakAverage
public import PaperFormalization.Internal.Section4BoundsPointwiseF

import all PaperFormalization.Internal.Section4BoundsGeometry
import all PaperFormalization.Internal.Section4BoundsPointwiseF

/-! # Lemma 4.1 with the explicit constant `section4BoundsConstant γ M`

New assembly (the frozen `∃ C` cannot be unpacked): re-runs the proof of
`section4_dimensional_reduction_of_integrability` with the explicit witness, plus antitonicity in `γ`. -/

set_option autoImplicit false
public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff BigOperators
open PaperFormalization
open PaperFormalization.Section4

namespace PaperFormalization.Internal

/-- `section4BoundsConstant` is antitone in `γ` on positive reals. -/
theorem section4_bounds_constant_antitone (γ₀ γ : ℝ) (hγ₀ : 0 < γ₀) (hle : γ₀ ≤ γ)
    (M : Fin 2 → ℝ) :
    section4BoundsConstant γ M ≤ section4BoundsConstant γ₀ M := by
  have hγ : 0 < γ := lt_of_lt_of_le hγ₀ hle
  have hs : 0 ≤ Real.sqrt (1 + M 0 ^ 2) + Real.sqrt (1 + M 1 ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hq : 0 ≤ M 0 ^ 2 + M 1 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h1 : 2 / γ ≤ 2 / γ₀ := div_le_div_of_nonneg_left (by norm_num) hγ₀ hle
  have h2 : (M 0 ^ 2 + M 1 ^ 2) / (2 * γ) ≤ (M 0 ^ 2 + M 1 ^ 2) / (2 * γ₀) :=
    div_le_div_of_nonneg_left hq (by positivity) (by linarith)
  unfold section4BoundsConstant
  nlinarith [mul_le_mul_of_nonneg_right h1 hs]

/-- Lemma 4.1 (dimensional reduction) with the explicit constant. -/
theorem section5_dimensional_reduction_explicit_of_integrability
    (h1 : section4_integrability_i_statement)
    (h2 : section4_integrability_ii_statement)
    (h3 : section4_integrability_iii_statement) :
    section5_dimensional_reduction_explicit_statement := by
  unfold section5_dimensional_reduction_explicit_statement
  intro n hn γ hγ M hM C R hR σ hσ hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂ h hgeom hNorm a Q
  exact (section3_gap_domain_exists n hn R c₁ c₂ ε hR hc₁ hε a Q
    (fun i => (h i).val) hgeom).elim fun W hWdata => by
      let hb := hWdata.2.1
      let hl := hWdata.2.2
      have hW := hWdata.1
      refine ⟨W, hb, hl, hW, fun g u hu => ?_⟩
      intro δ X V
      let Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
        ⟨section4FlatteningAnchorY Q ε R, section4FlatteningY_isOpen Q⟩
      let DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
        fun y => ContinuousLinearMap.adjoint (fderiv ℝ X y) (u.val.snd (X y))
      have hflat := section4_anchor_pullback_h1 hn hε hR hc₁ hc₂ h hgeom a Q W Y hW rfl u
      have hVm : MemLp V 2 (volume.restrict
          {y : EuclideanSpace ℝ (Fin n) | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) := hflat.1
      have hDVm : MemLp DV 2 (volume.restrict
          {y : EuclideanSpace ℝ (Fin n) | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) := hflat.2.1
      let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
        ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      let b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t =>
        (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (Q.symm (WithLp.toLp 2 (t, z)))
      let Db : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) := fun t =>
        (2 * ε)⁻¹ • ∫ z in Set.Ioo (-ε) ε, (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst
      have havg := memLp_fibreAverages_of_memLp Q hR hε V DV hVm hDVm
      have hwavg := has_weak_gradient_fibreAverage_of_memLp Q hR hε V DV hVm hDVm Y rfl hflat.2.2
      refine ⟨Y, rfl, DV, hflat.1, hflat.2.1, hflat.2.2, B, rfl, b, Db,
        havg.1, havg.2, hwavg, ?_⟩
      intro v d p c e s T tr
      let F := fun t => -((2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, d t z • c t z)) - e t • Db t
      let G₁ := fun t => γ⁻¹ * (s 0 t * tr 0 t + s 1 t * tr 1 t - 2 * b t)
      let G₂ := fun t => -γ⁻¹ * s 0 t * g 0 t - γ⁻¹ * s 1 t * g 1 t
      have hi := h1 n hn γ hγ M hM R hR σ hσ hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂ h hgeom hNorm a Q
        W hb hl hW g u hu
      have hii := h2 n hn γ hγ M hM R hR σ hσ hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂ h hgeom hNorm a Q
        W hb hl hW g u hu
      have hiii := h3 n hn γ hγ M hM R hR σ hσ hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂ h hgeom hNorm a Q
        W hb hl hW g u hu
      have htr := section4_trace_fibre_bounds hn hε hR hc₁ hc₂ h hgeom a Q W Y hb hl hW rfl u b
        (Filter.Eventually.of_forall fun _ => rfl)
      have hjet : ∀ i, (h i).val 0 = 0 ∧
          HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) 0 :=
        fun i => ⟨(hgeom.1 i).1, (hgeom.1 i).2.1⟩
      have hG₁ : MemLp G₁ 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) :=
        section4_assembly_memLp_g1 γ σ M hM h hNorm hjet tr b htr.1 havg.1
      have hfib := ae_integrable_fibres_of_memLp Q hR hε V DV hVm hDVm
      refine ⟨F, G₁, G₂, hii, hG₁, hiii, ?_, ?_⟩
      · filter_upwards [hfib, hi, htr.2, ae_restrict_mem Metric.isOpen_ball.measurableSet]
          with t ht hi httr htB
        refine ⟨ht.1, ht.2, hi.1, hi.2, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · exact section4_f_pointwise_bound_conditional γ ε μ hγ hε σ M hM h hNorm hjet htB
            d Db F hi.1 hi.2 rfl
        · exact section4_g1_pointwise_bound_conditional γ ε hγ hε σ M hM h hNorm hjet htB
            tr b (eLpNorm (d t) ∞ (volume.restrict (Set.Ioo (-ε) ε)))
            (httr 0) (httr 1) G₁ rfl
      · exact section4_reduced_equation n hn γ hγ M hM R hR σ hσ hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂
          h hgeom hNorm a Q W hb hl hW g u hu

/-- Lemma 4.1 (dimensional reduction) with the explicit constant `section4BoundsConstant γ M`. -/
theorem section5_dimensional_reduction_explicit :
    section5_dimensional_reduction_explicit_statement :=
  section5_dimensional_reduction_explicit_of_integrability
    section4_integrability_i section4_integrability_ii section4_integrability_iii

end PaperFormalization.Internal

end
