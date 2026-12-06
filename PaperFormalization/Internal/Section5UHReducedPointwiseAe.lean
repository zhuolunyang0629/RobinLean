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
public import PaperFormalization.Internal.Section5UHReducedPointwise
public import PaperFormalization.Internal.Section4BoundsGeometry
public import PaperFormalization.Frozen.Section4C2HolderNorm
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3SupNorm

/-! # Section 5 reduced data bounds (Lemma 5.5): PointwiseAe lemmas -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff
open PaperFormalization PaperFormalization.Section4 PaperFormalization.Sobolev

namespace PaperFormalization.Internal

theorem section5_rd_pointwise_ae {n : ℕ}
    (γ₀ γ μ R ε c₁ c₂ K Aq Cδ c5 CS0 CSγ Nμ CF CG : ℝ) (σ θ σ' : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hε : 0 < ε) (hγ₀ : 0 < γ₀) (hγle : γ₀ ≤ γ) (hc₁ : 0 < c₁)
    (hK : 0 ≤ K) (hM : ∀ i, 0 ≤ M i) (hAq : 0 < Aq) (hCδ : 0 < Cδ) (hc5 : 0 ≤ c5)
    (hCδd : Cδ = 1 + μ + Aq * R ^ (σ : ℝ)) (hc5d : c5 = γ₀⁻¹ * ((1 + M 0) + (1 + M 1)))
    (hCSpos : 0 < CSγ) (hCSle : CSγ ≤ CS0)
    (hσ'0r : 0 ≤ (σ' : ℝ)) (hσ'1r : (σ' : ℝ) < 1) (hσ'σr : (σ' : ℝ) ≤ (σ : ℝ))
    (hσ'θr : (σ' : ℝ) ≤ (θ : ℝ))
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (hnorm : ∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (he : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      |(h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2| ≤ Aq * ‖t‖ ^ (2 + (σ : ℝ)))
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hg : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      |g i t| ≤ K * ‖t‖ ^ (θ : ℝ))
    (b : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (Db F₀ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)))
    (G₁ G₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (dd vv : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ)
    (pp : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin (n - 1)))
    (S : Set (EuclideanSpace ℝ (Fin (n - 1)))) (hS : S = Metric.ball 0 R)
    (hNd : Nμ = Real.sqrt (max μ 1) / μ) (hCF0 : 0 ≤ CF) (hCG0 : 0 ≤ CG)
    (hCFd : CF = Nμ * ((CS0 * Cδ / 2) * R ^ (1 + 1 - 1 - (σ' : ℝ)) +
      (CS0 * Aq * (1 + M 0 + 2 * M 1)) * R ^ (2 + (σ : ℝ) + -1 - 1 - (σ' : ℝ))))
    (hCGd : CG = Nμ * ((CS0 * Cδ / 2) * R ^ (0 + 1 - 1 - ((σ' : ℝ) - 1)) +
      CS0 * R ^ (2 + 0 - 1 - ((σ' : ℝ) - 1)) + c5 * R ^ ((θ : ℝ) + 0 - 1 - ((σ' : ℝ) - 1))))
    (hpt : ∀ᵐ t ∂(volume.restrict S),
      b t = (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, vv t z ∧
      Db t = (2 * ε)⁻¹ • ∫ z in Set.Ioo (-ε) ε, pp t z ∧
      G₂ t = -γ⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h 0).val t‖ ^ 2) * g 0 t -
        γ⁻¹ * Real.sqrt (1 + ‖fderiv ℝ (h 1).val t‖ ^ 2) * g 1 t ∧
      ENNReal.ofReal ‖F₀ t‖ ≤ ENNReal.ofReal CSγ *
        (ENNReal.ofReal (ε * ‖t‖) * ENNReal.ofReal ((2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, |dd t z|) +
          ENNReal.ofReal |(h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2| * ENNReal.ofReal ‖Db t‖) ∧
      ENNReal.ofReal |G₁ t| ≤ ENNReal.ofReal CSγ *
        (ENNReal.ofReal ε * eLpNorm (dd t) ∞ (volume.restrict (Set.Ioo (-ε) ε)) +
          ENNReal.ofReal (‖t‖ ^ 2 * |b t|)))
    (hFib : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)),
      ‖t‖ < R / 2 → ∀ᵐ z ∂(volume.restrict (Set.Ioo (-ε) ε)),
        |vv t z| ≤ K ∧
        |dd t z| ≤ (|ε + (h 0).val t - (h 1).val t| / (2 * ε)) *
          (K * (ε + ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ))) ∧
        ‖pp t z‖ ≤ (1 + ‖fderiv ℝ (h 0).val t‖ + 2 * ‖fderiv ℝ (h 1).val t‖) *
          (K * (ε + ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ))))
    (hdae : ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)),
      AEStronglyMeasurable (dd t) (volume.restrict (Set.Ioo (-ε) ε))) :
    ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)),
      ‖t‖ < R / 2 → t ≠ 0 →
      ‖μ⁻¹ • F₀ t‖ / (‖t‖ ^ (σ' : ℝ) * (ε / μ + ‖t‖ ^ 2) ^ (1 - 1 / 2 : ℝ)) ≤
        (CF + CG + 1) * K ∧
      ‖μ⁻¹ * (G₁ t + G₂ t)‖ / (‖t‖ ^ ((σ' : ℝ) - 1) * (ε / μ + ‖t‖ ^ 2) ^ (1 - 1 / 2 : ℝ)) ≤
        (CF + CG + 1) * K := by
  subst hS
  filter_upwards [hpt, hFib, hdae, ae_restrict_mem (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin (n - 1)))) (ε := R))] with t hp hf hdt htB htR ht0
  obtain ⟨hbt, hDbt, hG2t, hFb, hGb⟩ := hp
  have htR' : ‖t‖ < R := by rw [mem_ball_zero_iff] at htB; exact htB
  have hr0 : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have hf' := hf htR
  have hgap0 : c₁ * ‖t‖ ^ 2 ≤ (h 0).val t - (h 1).val t := hgeom.2.1 t htB
  have hδ0 : 0 ≤ ε + (h 0).val t - (h 1).val t := by
    have := mul_nonneg hc₁.le (sq_nonneg ‖t‖)
    linarith
  have he1 := he t htB
  have hs2 : ((ε + ‖t‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 = ε + ‖t‖ ^ 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  have hrσ : ‖t‖ ^ (2 + (σ : ℝ)) ≤ ‖t‖ ^ 2 * R ^ (σ : ℝ) := by
    rw [Real.rpow_add hr0, Real.rpow_two]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr0.le htR'.le σ.coe_nonneg) (sq_nonneg _)
  have hδρ : ε + (h 0).val t - (h 1).val t ≤ Cδ * ((ε + ‖t‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [hs2]
    have h1 := (abs_le.1 he1).2
    exact section5_rd_delta_bound ε μ ‖t‖ _ Aq (R ^ (σ : ℝ)) Cδ _ hε hμ hAq
      (Real.rpow_nonneg hR.le _) (by ring) (h1.trans (mul_le_mul_of_nonneg_left hrσ hAq.le)) hCδd
  have hjet : ∀ i, (h i).val 0 = 0 ∧
      HasFDerivAt (h i).val (0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) 0 :=
    fun i => ⟨(hgeom.1 i).1, (hgeom.1 i).2.1⟩
  have hder : ∀ i, ‖fderiv ℝ (h i).val t‖ ≤ M i := fun i =>
    (section4_c2_graph_deriv_norm_bounds σ (h i) (M i) (hM i) (hnorm i) (hjet i).2 htB).2
  have hG2 : |G₂ t| ≤ c5 * K * ‖t‖ ^ (θ : ℝ) := by
    rw [hG2t, hc5d]
    refine section5_rd_G2_bound γ₀ γ (M 0) (M 1) K (‖t‖ ^ (θ : ℝ)) _ _ _ _ hγ₀ hγle
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_ ?_ (hg 0 t htB) (hg 1 t htB) hK
      (Real.rpow_nonneg (norm_nonneg _) _) (hM 0) (hM 1)
    · exact section5_rd_sqrt_le_one_add _ _ (norm_nonneg _) (hder 0)
    · exact section5_rd_sqrt_le_one_add _ _ (norm_nonneg _) (hder 1)
  have hKρ : 0 ≤ K * (ε + ‖t‖ ^ 2) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg hK (Real.rpow_nonneg (by positivity) _)
  have key := section5_rd_pointwise_final ε μ R (σ : ℝ) (σ' : ℝ) (θ : ℝ) K CSγ CS0 Aq Cδ
    (1 + M 0 + 2 * M 1) c5 t (dd t) (vv t) (pp t) (F₀ t) (Db t) (G₁ t) (G₂ t)
    ((h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2) (ε + (h 0).val t - (h 1).val t) (b t) hμ hε hr0 htR'
    hK hCSpos.le hCSle hAq.le hCδ.le (by linarith [hM 0, hM 1]) hc5 hσ'0r hσ'1r hσ'σr hσ'θr hδ0 hδρ he1 hdt
    (by
      filter_upwards [hf'] with z hz
      have := hz.2.1
      rwa [abs_of_nonneg hδ0] at this)
    (by
      filter_upwards [hf'] with z hz
      refine hz.2.2.trans (mul_le_mul_of_nonneg_right ?_ hKρ)
      have := hder 0
      have := hder 1
      have := hM 0
      have := hM 1
      linarith)
    (by filter_upwards [hf'] with z hz using hz.1)
    hbt hDbt hFb hGb hG2
  obtain ⟨k1, k2⟩ := key
  rw [← hNd] at k1 k2
  constructor
  · refine k1.trans ?_
    have : K * Nμ * ((CS0 * Cδ / 2) * R ^ (1 + 1 - 1 - (σ' : ℝ)) +
        (CS0 * Aq * (1 + M 0 + 2 * M 1)) * R ^ (2 + (σ : ℝ) + -1 - 1 - (σ' : ℝ))) = K * CF := by
      rw [hCFd]; ring
    rw [this]; exact section5_rd_mul_le K CF CG hK hCF0 hCG0
  · refine k2.trans ?_
    have : K * Nμ * ((CS0 * Cδ / 2) * R ^ (0 + 1 - 1 - ((σ' : ℝ) - 1)) +
        CS0 * R ^ (2 + 0 - 1 - ((σ' : ℝ) - 1)) + c5 * R ^ ((θ : ℝ) + 0 - 1 - ((σ' : ℝ) - 1))) =
        K * CG := by rw [hCGd]; ring
    rw [this]; exact section5_rd_mul_le' K CF CG hK hCF0 hCG0

theorem section5_rd_const_exists (γ₀ μ R CS0 Aq : ℝ) (σ θ σ' : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hγ₀ : 0 < γ₀) (hM : ∀ i, 0 ≤ M i) (hAq : 0 < Aq) (hCS0 : 0 < CS0) :
    ∃ Cδ c5 Nμ CF CG : ℝ, 0 < Cδ ∧ 0 ≤ c5 ∧ 0 ≤ CF ∧ 0 ≤ CG ∧
      Cδ = 1 + μ + Aq * R ^ (σ : ℝ) ∧ c5 = γ₀⁻¹ * ((1 + M 0) + (1 + M 1)) ∧
      Nμ = Real.sqrt (max μ 1) / μ ∧
      CF = Nμ * ((CS0 * Cδ / 2) * R ^ (1 + 1 - 1 - (σ' : ℝ)) +
        (CS0 * Aq * (1 + M 0 + 2 * M 1)) * R ^ (2 + (σ : ℝ) + -1 - 1 - (σ' : ℝ))) ∧
      CG = Nμ * ((CS0 * Cδ / 2) * R ^ (0 + 1 - 1 - ((σ' : ℝ) - 1)) +
        CS0 * R ^ (2 + 0 - 1 - ((σ' : ℝ) - 1)) + c5 * R ^ ((θ : ℝ) + 0 - 1 - ((σ' : ℝ) - 1))) := by
  have hCδ0 : 0 < 1 + μ + Aq * R ^ (σ : ℝ) := by positivity
  have hc50 : 0 ≤ γ₀⁻¹ * ((1 + M 0) + (1 + M 1)) := by
    have := hM 0; have := hM 1; positivity
  have hN0 : 0 < Real.sqrt (max μ 1) / μ :=
    div_pos (Real.sqrt_pos.2 (lt_max_of_lt_right one_pos)) hμ
  refine ⟨_, _, _, _, _, hCδ0, hc50, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · have := hM 0; have := hM 1; positivity
  · positivity

end PaperFormalization.Internal
