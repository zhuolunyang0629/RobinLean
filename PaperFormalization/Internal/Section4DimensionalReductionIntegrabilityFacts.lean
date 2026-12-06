module

public import PaperFormalization.Internal.Section4DimensionalReductionAssemblyIntegrability
public import PaperFormalization.Internal.Section4IntegrabilityFibres
public import PaperFormalization.Internal.Section4IntegrabilityF
public import PaperFormalization.Internal.Section4IntegrabilityG2
public import PaperFormalization.Internal.Section4TraceFibreTransport
public import PaperFormalization.Internal.Section4FibreWeakAverage

/-! The three canonical integrability inputs for the dimensional reduction assembly. -/

set_option autoImplicit false
public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff BigOperators
open PaperFormalization PaperFormalization.Section4

namespace PaperFormalization.Internal

/-- Almost every canonical vertical fibre has integrable absolute derivative and cross-term. -/
theorem section4_integrability_i : section4_integrability_i_statement := by
  intro n hn γ hγ M hM R hR σ hσ0 hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂
    h hgeom hNorm a Q W hb hl hW g u hsol
  intro δ X V DV B v d p c e s T tr b Db F G₁ G₂
  let Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨section4FlatteningAnchorY Q ε R, section4FlatteningY_isOpen Q⟩
  have hflat := section4_anchor_pullback_h1 hn hε hR hc₁ hc₂ h hgeom a Q W Y hW rfl u
  have hVm : MemLp V 2 (volume.restrict
      {y : EuclideanSpace ℝ (Fin n) | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) := hflat.1
  have hDVm : MemLp DV 2 (volume.restrict
      {y : EuclideanSpace ℝ (Fin n) | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) := hflat.2.1
  have havg := memLp_fibreAverages_of_memLp Q hR hε V DV hVm hDVm
  have hwavg := has_weak_gradient_fibreAverage_of_memLp Q hR hε V DV hVm hDVm Y rfl hflat.2.2
  exact section4_ae_integrable_d_and_cross hn γ hγ M hM R hR σ hσ0 hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂
    h hgeom hNorm a Q W hb hl hW g u hsol Y rfl DV hDVm B rfl b Db
    havg.1 havg.2 hwavg

/-- The canonical literal reduced forcing belongs to L². -/
theorem section4_integrability_ii : section4_integrability_ii_statement := by
  intro n hn γ hγ M hM R hR σ hσ0 hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂
    h hgeom hNorm a Q W hb hl hW g u hsol
  intro δ X V DV B v d p c e s T tr b Db F G₁ G₂
  let Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨section4FlatteningAnchorY Q ε R, section4FlatteningY_isOpen Q⟩
  have hflat := section4_anchor_pullback_h1 hn hε hR hc₁ hc₂ h hgeom a Q W Y hW rfl u
  have hVm : MemLp V 2 (volume.restrict
      {y : EuclideanSpace ℝ (Fin n) | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) := hflat.1
  have hDVm : MemLp DV 2 (volume.restrict
      {y : EuclideanSpace ℝ (Fin n) | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) := hflat.2.1
  have havg := memLp_fibreAverages_of_memLp Q hR hε V DV hVm hDVm
  have hwavg := has_weak_gradient_fibreAverage_of_memLp Q hR hε V DV hVm hDVm Y rfl hflat.2.2
  exact (section4_memLp_F_and_fibre_averages hn γ hγ M hM R hR σ hσ0 hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂
    h hgeom hNorm a Q W hb hl hW g u hsol Y rfl DV hDVm B rfl b Db
    havg.1 havg.2 hwavg).elim fun F' hF => by
      have heq : F' = F := funext hF.2.2.2.2.2
      rw [← heq]
      exact hF.1

/-- The canonical reduced boundary forcing is locally integrable. -/
theorem section4_integrability_iii : section4_integrability_iii_statement := by
  intro n hn γ hγ M hM R hR σ hσ0 hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂
    h hgeom hNorm a Q W hb hl hW g u hsol
  intro δ X V DV B v d p c e s T tr b Db F G₁ G₂
  let Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨section4FlatteningAnchorY Q ε R, section4FlatteningY_isOpen Q⟩
  have hflat := section4_anchor_pullback_h1 hn hε hR hc₁ hc₂ h hgeom a Q W Y hW rfl u
  have hVm : MemLp V 2 (volume.restrict
      {y : EuclideanSpace ℝ (Fin n) | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) := hflat.1
  have hDVm : MemLp DV 2 (volume.restrict
      {y : EuclideanSpace ℝ (Fin n) | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) := hflat.2.1
  have havg := memLp_fibreAverages_of_memLp Q hR hε V DV hVm hDVm
  have hwavg := has_weak_gradient_fibreAverage_of_memLp Q hR hε V DV hVm hDVm Y rfl hflat.2.2
  exact section4_G₂_locallyIntegrable hn γ hγ M hM R hR σ hσ0 hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂
    h hgeom hNorm a Q W hb hl hW g u hsol Y rfl DV hDVm B rfl b Db
    havg.1 havg.2 hwavg

end PaperFormalization.Internal

end
