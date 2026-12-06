module

public import PaperFormalization.Internal.Section8StatementsTop
public import PaperFormalization.Internal.Section8RedAux
public import PaperFormalization.Internal.Section8RedPointwise
public import PaperFormalization.Internal.Section4DimensionalReductionAssembly
public import PaperFormalization.Internal.Section4DimensionalReductionIntegrabilityFacts
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import all PaperFormalization.Internal.Section4BoundsGeometry
import all PaperFormalization.Internal.Section4BoundsPointwiseF

/-! # Section 8 RED: variable Lemma 4.1 via the datum transfer

`section8_reduced_equation_of_dt`: the datum transfer DT (at `γ = 1`) turns a variable local
solution into a constant-`γ` one; the frozen Lemma 4.1 pieces (the Internal proofs behind
`Section4.dimensional_reduction`: pullback, fibre averages, integrability facts, reduced equation,
trace-fibre oscillation) then give the reduced equation, re-centred at `γ̄`. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff BigOperators
open PaperFormalization PaperFormalization.Section4 PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

theorem section8_reduced_equation_of_dt :
    A52.s8_datum_transfer_statement → A52.s8_reduced_equation_statement := by
  intro hDT n hn γ₀ Λ hγ₀ M hM
  have hC1 := section4_bounds_constant_facts 1 M one_pos hM
  have hC2 := section4_bounds_constant_facts γ₀ M hγ₀ hM
  refine ⟨section4BoundsConstant 1 M + section4BoundsConstant γ₀ M, by linarith [hC1.1, hC2.1],
    fun R hR σ hσ hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂ h hgeom hNorm a Q => ?_⟩
  exact (section3_gap_domain_exists n hn R c₁ c₂ ε hR hc₁ hε a Q
    (fun i => (h i).val) hgeom).elim fun W hWdata => by
      let hb := hWdata.2.1
      let hl := hWdata.2.2
      have hW := hWdata.1
      refine ⟨W, hb, hl, hW, fun Γ g u hbond hsol => ?_⟩
      intro γbar δ X V
      have hcont : ∀ i, ContinuousOn (fun t => (h i).val t) (Metric.ball 0 R) :=
        fun i => (h i).property.continuousOn
      have hu1 := hDT n hn W hb hl a Q ε R 1 one_pos Γ (fun i => (h i).val) g u hcont hsol
      let g' : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t =>
        s8FaceTrace n hn W hb hl a Q ε (fun i => (h i).val) u i t +
          1 / Γ i t * (g i t - s8FaceTrace n hn W hb hl a Q ε (fun i => (h i).val) u i t)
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
      let G₁ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t =>
        (Γ 0 t)⁻¹ * s 0 t * (tr 0 t - b t) + (Γ 1 t)⁻¹ * s 1 t * (tr 1 t - b t) +
          ((Γ 0 t)⁻¹ * (s 0 t - 1) + (Γ 1 t)⁻¹ * (s 1 t - 1)) * b t
      let G₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t =>
        -(Γ 0 t)⁻¹ * s 0 t * g 0 t - (Γ 1 t)⁻¹ * s 1 t * g 1 t
      have hi := section4_integrability_i n hn 1 one_pos M hM R hR σ hσ hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂
        h hgeom hNorm a Q W hb hl hW g' u hu1
      have hii := section4_integrability_ii n hn 1 one_pos M hM R hR σ hσ hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂
        h hgeom hNorm a Q W hb hl hW g' u hu1
      have hiii := section4_integrability_iii n hn 1 one_pos M hM R hR σ hσ hσ1 ε hε μ c₁ c₂ hμ
        hc₁ hc₂ h hgeom hNorm a Q W hb hl hW g' u hu1
      have hred := section4_reduced_equation n hn 1 one_pos M hM R hR σ hσ hσ1 ε hε μ c₁ c₂ hμ
        hc₁ hc₂ h hgeom hNorm a Q W hb hl hW g' u hu1
      have htr := section4_trace_fibre_bounds hn hε hR hc₁ hc₂ h hgeom a Q W Y hb hl hW rfl u b
        (Filter.Eventually.of_forall fun _ => rfl)
      have hjet : ∀ i, (h i).val 0 = 0 ∧
          HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) 0 :=
        fun i => ⟨(hgeom.1 i).1, (hgeom.1 i).2.1⟩
      -- coefficient facts
      have hΓm : ∀ i, AEStronglyMeasurable (Γ i) (volume.restrict (Metric.ball 0 R)) := fun i =>
        ((hbond i).2.1.continuousOn).aestronglyMeasurable Metric.isOpen_ball.measurableSet
      have hΓinv : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
          0 ≤ (Γ i t)⁻¹ ∧ (Γ i t)⁻¹ ≤ γ₀⁻¹ := by
        intro i t ht
        have h1 := ((hbond i).1 t ht).1
        exact ⟨inv_nonneg.mpr (hγ₀.le.trans h1), inv_anti₀ hγ₀ h1⟩
      have hsm : ∀ i, Measurable (s i) := fun i =>
        Real.continuous_sqrt.measurable.comp
          (measurable_const.add ((measurable_fderiv ℝ (h i).val).norm.pow_const 2))
      have hsb : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
          1 ≤ s i t ∧ s i t ≤ Real.sqrt (1 + M i ^ 2) := fun i t ht => by
        have := section4_bounds_scale_facts σ M hM h hNorm hjet ht i
        exact ⟨this.1, this.2.1⟩
      have hwm : ∀ i, AEStronglyMeasurable (fun t => (Γ i t)⁻¹)
          (volume.restrict (Metric.ball 0 R)) := fun i => (hΓm i).aemeasurable.inv.aestronglyMeasurable
      have hsa : ∀ i, AEStronglyMeasurable (s i) (volume.restrict (Metric.ball 0 R)) := fun i =>
        (hsm i).aestronglyMeasurable
      -- L∞ coefficients
      have hc0 : ∀ i : Fin 2, MemLp (fun t => (Γ i t)⁻¹ * s i t) ⊤
          (volume.restrict (Metric.ball 0 R)) := fun i =>
        section8_red_memLp_top _ ((hwm i).mul (hsa i)) (γ₀⁻¹ * Real.sqrt (1 + M i ^ 2))
          (fun t ht => by
            have h1 := hΓinv i t ht
            have h2 := hsb i t ht
            rw [abs_of_nonneg (mul_nonneg h1.1 (by linarith [h2.1]))]
            exact mul_le_mul h1.2 h2.2 (by linarith [h2.1]) (inv_nonneg.mpr hγ₀.le))
      have hc2 : MemLp (fun t => (Γ 0 t)⁻¹ * (s 0 t - 1) + (Γ 1 t)⁻¹ * (s 1 t - 1)) ⊤
          (volume.restrict (Metric.ball 0 R)) :=
        section8_red_memLp_top _ (((hwm 0).mul ((hsa 0).sub aestronglyMeasurable_const)).add
          ((hwm 1).mul ((hsa 1).sub aestronglyMeasurable_const)))
          (γ₀⁻¹ * Real.sqrt (1 + M 0 ^ 2) + γ₀⁻¹ * Real.sqrt (1 + M 1 ^ 2))
          (fun t ht => by
            have h10 := hΓinv 0 t ht
            have h11 := hΓinv 1 t ht
            have h20 := hsb 0 t ht
            have h21 := hsb 1 t ht
            have hnn : 0 ≤ (Γ 0 t)⁻¹ * (s 0 t - 1) + (Γ 1 t)⁻¹ * (s 1 t - 1) :=
              add_nonneg (mul_nonneg h10.1 (by linarith [h20.1]))
                (mul_nonneg h11.1 (by linarith [h21.1]))
            rw [abs_of_nonneg hnn]
            have a0 : (Γ 0 t)⁻¹ * (s 0 t - 1) ≤ γ₀⁻¹ * Real.sqrt (1 + M 0 ^ 2) :=
              mul_le_mul h10.2 (by linarith [h20.2]) (by linarith [h20.1]) (inv_nonneg.mpr hγ₀.le)
            have a1 : (Γ 1 t)⁻¹ * (s 1 t - 1) ≤ γ₀⁻¹ * Real.sqrt (1 + M 1 ^ 2) :=
              mul_le_mul h11.2 (by linarith [h21.2]) (by linarith [h21.1]) (inv_nonneg.mpr hγ₀.le)
            linarith)
      have hG₁ : MemLp G₁ 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) :=
        section8_red_memLp_g1 (htr.1 0) (htr.1 1) havg.1 (hc0 0) (hc0 1) hc2
      have hk : ∀ i : Fin 2, MemLp (fun t => s i t * (1 - (Γ i t)⁻¹)) ⊤
          (volume.restrict (Metric.ball 0 R)) := fun i =>
        section8_red_memLp_top _ ((hsa i).mul (aestronglyMeasurable_const.sub (hwm i)))
          (Real.sqrt (1 + M i ^ 2) * (1 + γ₀⁻¹)) (fun t ht => by
            have h1 := hΓinv i t ht
            have h2 := hsb i t ht
            have hsn : 0 ≤ s i t := by linarith [h2.1]
            rw [abs_mul, abs_of_nonneg hsn]
            have habs : |1 - (Γ i t)⁻¹| ≤ 1 + γ₀⁻¹ := by
              have := abs_sub (1 : ℝ) ((Γ i t)⁻¹)
              rw [abs_one, abs_of_nonneg h1.1] at this
              linarith [h1.2]
            exact mul_le_mul h2.2 habs (abs_nonneg _) (Real.sqrt_nonneg _))
      have hG₂ : LocallyIntegrableOn G₂ (B : Set (EuclideanSpace ℝ (Fin (n - 1)))) volume := by
        have hmain := section8_red_locInt (R := R)
          (G := fun t => -(1 : ℝ)⁻¹ * s 0 t * g' 0 t - (1 : ℝ)⁻¹ * s 1 t * g' 1 t)
          (k0 := fun t => s 0 t * (1 - (Γ 0 t)⁻¹)) (k1 := fun t => s 1 t * (1 - (Γ 1 t)⁻¹))
          hiii (htr.1 0) (htr.1 1) (hk 0) (hk 1)
        have heq : G₂ = fun t => (-(1 : ℝ)⁻¹ * s 0 t * g' 0 t - (1 : ℝ)⁻¹ * s 1 t * g' 1 t) +
            s 0 t * (1 - (Γ 0 t)⁻¹) * tr 0 t + s 1 t * (1 - (Γ 1 t)⁻¹) * tr 1 t := by
          funext t
          show -(Γ 0 t)⁻¹ * s 0 t * g 0 t - (Γ 1 t)⁻¹ * s 1 t * g 1 t = _
          simp only [g', inv_one, one_div]
          have e0 : s8FaceTrace n hn W hb hl a Q ε (fun i => (h i).val) u 0 t = tr 0 t := rfl
          have e1 : s8FaceTrace n hn W hb hl a Q ε (fun i => (h i).val) u 1 t = tr 1 t := rfl
          rw [e0, e1]
          ring
        rw [heq]
        exact hmain
      refine ⟨F, G₁, G₂, hii, hG₁, hG₂, ?_, ?_⟩
      · have hfib := ae_integrable_fibres_of_memLp Q hR hε V DV hVm hDVm
        filter_upwards [hfib, hi, htr.2, ae_restrict_mem Metric.isOpen_ball.measurableSet]
          with t ht hit httr htB
        refine ⟨ht.1, ht.2, hit.1, hit.2, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · exact le_trans (section4_f_pointwise_bound_conditional 1 ε μ one_pos hε σ M hM h hNorm
            hjet htB d Db F hit.1 hit.2 rfl)
            (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith [hC2.1])) le_rfl)
        · exact le_trans (section8_red_g1_pointwise γ₀ ε hγ₀ hε σ M hM h hNorm hjet htB tr b
            (eLpNorm (d t) ∞ (volume.restrict (Set.Ioo (-ε) ε))) (httr 0) (httr 1)
            (fun i => (Γ i t)⁻¹) (fun i => hΓinv i t htB) (G₁ t) rfl)
            (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith [hC1.1])) le_rfl)
      · intro ψ hψ hcψ hsψ
        obtain ⟨hr1, hr2, hr3⟩ := hred ψ hψ hcψ hsψ
        have hfun : (fun t => (2 * γbar⁻¹ * b t + G₁ t + G₂ t +
            ((Γ 0 t)⁻¹ - (Γ 0 0)⁻¹ + (Γ 1 t)⁻¹ - (Γ 1 0)⁻¹) * b t) * ψ t) =
            fun t => (2 * (1 : ℝ)⁻¹ * b t + (1 : ℝ)⁻¹ * (s 0 t * tr 0 t + s 1 t * tr 1 t - 2 * b t) +
              (-(1 : ℝ)⁻¹ * s 0 t * g' 0 t - (1 : ℝ)⁻¹ * s 1 t * g' 1 t)) * ψ t := by
          funext t
          exact section8_red_integrand_eq (Γ 0 t) (Γ 1 t) (Γ 0 0) (Γ 1 0) (s 0 t) (s 1 t)
            (tr 0 t) (tr 1 t) (b t) (g 0 t) (g 1 t) (ψ t)
        refine ⟨hr1, ?_, ?_⟩
        · rw [hfun]; exact hr2
        · rw [hfun]; exact hr3

end PaperFormalization.Internal

end
