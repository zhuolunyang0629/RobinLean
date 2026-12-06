module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Support
public import PaperFormalization.Internal.Section5UHStatementsA3B
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import PaperFormalization.Internal.Section5UHStatementsA3
public import PaperFormalization.Internal.Section5UHDimensionalReductionExplicit
public import PaperFormalization.Internal.Section5QuadraticRemainder
public import PaperFormalization.Internal.Section5UHReducedFibre
public import PaperFormalization.Internal.Section5UHReducedPointwiseAe
public import PaperFormalization.Internal.Section5UHReducedPackage
public import PaperFormalization.Internal.Section5UHReducedTransport

/-! # Section 5 reduced data bounds (Lemma 5.5): data lemmas -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff
open PaperFormalization PaperFormalization.Section4 PaperFormalization.Sobolev

namespace PaperFormalization.Internal

theorem section5_reduced_data_bounds : reduced_data_bounds_statement := by
  unfold reduced_data_bounds_statement
  intro n hn γ₀ μ R σ θ σ' M hμ hR hσ hσ1 hγ₀ hσ'0 hσ'σ hσ'θ hM
  obtain ⟨Aq, hAq, hAqp⟩ := section5_quadratic_remainder_uniform (n - 1) R μ hR hμ σ hσ hσ1 M hM
  have hCS := section4_bounds_constant_facts γ₀ M hγ₀ hM
  obtain ⟨CS0, hCS0def⟩ : ∃ x, x = section4BoundsConstant γ₀ M := ⟨_, rfl⟩
  have hCS0 : 0 < CS0 := by rw [hCS0def]; exact hCS.1
  obtain ⟨Cδ, c5, Nμ, CF, CG, hCδ0, hc50, hCF0, hCG0, hCδd, hc5d, hNd, hCFd, hCGd⟩ :=
    section5_rd_const_exists γ₀ μ R CS0 Aq σ θ σ' M hμ hR hγ₀ hM hAq hCS0
  refine ⟨CF + CG + 1, by positivity, ?_⟩
  intro γ hγ hγle ε hε c₁ c₂ hc₁ hc₂ h hgeom hnorm hgap a Q W hb hl hW g u V K hK hu hVC hVu hVbd
    hgrad hg
  intro B δ X
  have hCSle : section4BoundsConstant γ M ≤ CS0 := by
    rw [hCS0def]; exact section4_bounds_constant_antitone γ₀ γ hγ₀ hγle M
  have hCSpos := (section4_bounds_constant_facts γ M hγ hM).1
  have hσ'0r : 0 ≤ (σ' : ℝ) := σ'.coe_nonneg
  have hσ'σr : (σ' : ℝ) ≤ (σ : ℝ) := NNReal.coe_le_coe.2 hσ'σ
  have hσ'θr : (σ' : ℝ) ≤ (θ : ℝ) := NNReal.coe_le_coe.2 hσ'θ
  have hσ'1r : (σ' : ℝ) < 1 := hσ'σr.trans_lt (by exact_mod_cast hσ1)
  obtain ⟨W', hb', hl', hW', H⟩ := section5_dimensional_reduction_explicit n hn γ hγ M hM R hR σ
    hσ hσ1 ε hε μ c₁ c₂ hμ hc₁ hc₂ h hgeom hnorm a Q
  have hWW : W = W' := TopologicalSpace.Opens.ext (hW.trans hW'.symm)
  subst hWW
  obtain ⟨Y, hY, DV, hVm, hDVm, hDVw, B', hB', b, Db, hbm, hDbm, hbw, F₀, G₁, G₂, hFm, hG₁m,
    hG₂li, hpt, htest⟩ := H g u hu
  have hFib := section5_rd_fibre_facts hn hε hR hc₁ hc₂ h hgeom a Q W Y hW' hY u V hVC hVu hVbd
    hgrad DV hDVw
  have hdae := section5_rd_dd_aesm Q R ε DV (by rw [← hY]; exact hDVm.aestronglyMeasurable)
  have hmain := section5_rd_pointwise_ae γ₀ γ μ R ε c₁ c₂ K Aq Cδ c5 CS0
    (section4BoundsConstant γ M) Nμ CF CG σ θ σ' M hμ hR hε hγ₀ hγle hc₁ hK hM hAq hCδ0 hc50
    hCδd hc5d hCSpos hCSle hσ'0r hσ'1r hσ'σr hσ'θr h hgeom hnorm
    (fun t ht => (hAqp h hnorm hgap t ht).1) g hg b Db F₀ G₁ G₂
    (fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z)))) ).snd)
    (fun t z => u.val.fst (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z)))))
    (fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst) (B' : Set _) hB' hNd hCF0 hCG0 hCFd hCGd
    (hpt.mono fun t ht => by
      obtain ⟨-, -, -, -, hb1, hDb1, -, -, hG21, hFb1, hGb1⟩ := ht
      exact ⟨hb1, hDb1, hG21, hFb1, hGb1⟩)
    (hFib.mono fun t ht htR => (ht htR).mono fun z hz => ⟨hz.2.1, hz.2.2.1, hz.2.2.2⟩)
    hdae
  have hweights := section5_rd_weighted_of_pointwise R ε μ (σ' : ℝ) ((CF + CG + 1) * K) hR hμ hε
    (B' : Set _) hB' F₀ G₁ G₂ hFm.aestronglyMeasurable hG₁m.aestronglyMeasurable
    hG₂li.aestronglyMeasurable hmain
  obtain ⟨w, hwb, hred⟩ := section5_rd_package R ε μ γ hR hε hμ hγ B' hB' b Db F₀ G₁ G₂ hbm hDbm
    hbw hFm hG₁m hG₂li htest
  refine ⟨w, fun t => μ⁻¹ • F₀ t, fun t => μ⁻¹ * (G₁ t + G₂ t), ?_, hred, hweights.1,
    hweights.2⟩
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by linarith)
  have hsub' : Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2) ⊆ (B' : Set _) := by
    rw [hB']; exact hsub
  have hXeq : ∀ (t : EuclideanSpace ℝ (Fin (n - 1))) (z : ℝ),
      section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))) =
        a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + (h 1).val t + δ t * (z + ε) / (2 * ε))) := by
    intro t z
    rw [← section4FlatteningMap_eq_anchorX]
    simp [section4FlatteningMap, section4FlatteningDelta, δ, mul_div_assoc]
  exact section5_rd_w_formula R ε b _
    (fun t z => u.val.fst (section4FlatteningAnchorX ε h a Q (Q.symm (WithLp.toLp 2 (t, z))))) V
    (fun t z => a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + (h 1).val t + δ t * (z + ε) / (2 * ε))))
    hwb
    ((ae_restrict_of_ae_restrict_of_subset hsub' hpt).mono fun t ht => ht.2.2.2.2.1)
    ((ae_restrict_of_ae_restrict_of_subset hsub hFib).mono fun t ht htR =>
      (ht htR).mono fun z hz => hz.1.trans (congrArg V (hXeq t z)))

end PaperFormalization.Internal
