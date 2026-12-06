module

public import PaperFormalization.Internal.Section3FirstEstimateStatement
public import PaperFormalization.Internal.Section3FirstEstimateCore
public import PaperFormalization.Internal.Section3SlabRegularity
public import PaperFormalization.Internal.Section3LocalChart
public import PaperFormalization.Internal.Section3AffineData
public import PaperFormalization.Internal.Section3AffineBridgeC1
public import PaperFormalization.Internal.Section3PatchGeometry
public import PaperFormalization.Internal.Section3LocalChartMaps
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Set

/-! # Section 3 first estimate (`section3_first_estimate`), conditional on the Neumann form

`section3_first_estimate_of_neumann_form` proves `section3_first_estimate_statement` (whose first
hypothesis is the Dong premise) from `section3_first_estimate_neumann_input`, the verbatim
body of `section3_neumann_form_statement`, taken as an explicit hypothesis. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- The first estimate (`section3_first_estimate_statement`), conditional on the Neumann form (taken as the
explicit hypothesis `section3_first_estimate_neumann_input`, the verbatim body of
`section3_neumann_form_statement`); the Dong premise is the first hypothesis of the statement. -/
theorem section3_first_estimate_of_neumann_form (hL2 : section3_first_estimate_neumann_input) :
    section3_first_estimate_statement := by
  intro hDong27 n hn β hβ0 hβ1 γ₀ R c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨ν, K₂, hν, hK₂, hL2'⟩ := hL2 n hn β hβ0 hβ1 γ₀ R c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨Nx, hNx, hX2⟩ := section3_slab_regularity hDong27 n hn β hβ0 hβ1 ν K₂ R hν hK₂ hR
  obtain ⟨κ, KL, hκ, hκKL, hL1⟩ := section3_local_chart n hn R c₁ c₂ hR hc₁ hc₂
  obtain ⟨CA, hCA, hA1d⟩ := section3_affine_data (n - 1) β hβ0 hβ1 γ₀ R c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨κ₁, κ₂, hκ₁, -, hD1⟩ := section3_patch_geometry (n - 1) R c₁ c₂ hR hc₁ hc₂
  have hKL : 0 < KL := hκ.trans_le hκKL
  refine ⟨(KL ^ (β : ℝ) * KL + KL ^ 4 + 3 * KL) *
      (Nx * (2 * CA + KL / κ * (1 + CA * (R / 2) * CA + CA))) + 3 * (CA / γ₀ * CA),
    by positivity, ?_⟩
  intro γ ε hγ hε _hεR a Q h hg W hb hl hW g u hgH hrobin x₀ hx₀
  dsimp only
  intro hlegal
  have hξ : (Q (x₀ - a)).fst ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
    obtain ⟨-, hx₀R, -, -, -⟩ := hx₀
    rwa [Metric.mem_ball, dist_zero_right]
  generalize (Q (x₀ - a)).fst = ξ at hξ hlegal ⊢
  have hγpos : 0 < γ := hγ₀.trans_le hγ
  obtain ⟨hr, -, -, hrR, hball, -, -, -⟩ := hD1 ε h ξ hε hg hξ hlegal
  -- the affine data at ξ
  obtain ⟨-, -, hA, hc4, hc5, hc6, hc7⟩ := hA1d ε γ h g ξ hε hγ hg hξ hgH hlegal
  generalize (g 0 ξ - g 1 ξ) /
      (ε / 2 + h 0 ξ + γ / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2) -
        (-ε / 2 + h 1 ξ - γ / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2))) = A₀ at hA hc4 hc5
  generalize (g 0 ξ + g 1 ξ) / 2 +
      ((ε / 2 + h 0 ξ + γ / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2)) *
          (g 1 ξ - (g 0 ξ + g 1 ξ) / 2) -
        (-ε / 2 + h 1 ξ - γ / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2)) *
          (g 0 ξ - (g 0 ξ + g 1 ξ) / 2)) /
      (ε / 2 + h 0 ξ + γ / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2) -
        (-ε / 2 + h 1 ξ - γ / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2))) = B₀ at hc4 hc5
  -- subtract the affine correction B₀ + A₀ xₙ
  obtain ⟨u', gNew, hu', hgNew, hrobin'⟩ := section3_affine_bridge n hn ε γ R c₁ c₂ hε hγpos hR
    hc₁ hc₂ h hg a Q W hb hl hW g u hrobin B₀ A₀ 0
  have hagree : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      gNew i t = (fun i t => g i t - B₀ - A₀ * ((if i = 0 then ε / 2 else -ε / 2) + h i t) -
        γ * ((if i = 0 then A₀ else -A₀) / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))) i t := by
    intro i t ht
    rw [hgNew i t ht]
    simp only [inner_zero_left, neg_zero, zero_add, zero_sub, sub_zero]
  have hgNewH : ∀ i, section3HolderNorm β (Metric.ball 0 R) (gNew i) < (⊤ : ℝ≥0∞) := by
    intro i
    rw [section3_first_estimate_holderNorm_congr β (hagree i)]
    exact section3_first_estimate_gt_holderNorm_lt_top hβ0 hβ1 hR hc₂ hg hgH ε γ A₀ B₀
      hγpos.le i
  -- finiteness of G and J
  have hGfin : section3HolderSeminorm β (section3DatumPatch R ξ (4 * section3Scale ε ξ)) (g 0) +
      section3HolderSeminorm β (section3DatumPatch R ξ (4 * section3Scale ε ξ)) (g 1) ≠ ⊤ := by
    have hS : section3DatumPatch R ξ (4 * section3Scale ε ξ) ⊆ Metric.ball 0 R :=
      Set.inter_subset_left
    exact ENNReal.add_ne_top.2 ⟨(section3_first_estimate_holderSeminorm_lt_top_of_subset β hS _
      ((section3HolderNorm_lt_top_iff β _ _).1 (hgH 0)).2).ne,
      (section3_first_estimate_holderSeminorm_lt_top_of_subset β hS _
      ((section3HolderNorm_lt_top_iff β _ _).1 (hgH 1)).2).ne⟩
  obtain ⟨hDle, hDtop⟩ := section3_first_estimate_D_le β hr hball hagree hc5 hGfin
    ENNReal.ofReal_ne_top
  -- Neumann form for (u', gNew)
  obtain ⟨A, B, b, F, c, f, hH1, hAc, hBc, hFc, hbm, hcm, hfm, hAell, hBbd, hAlip, hFf, hFhol,
    heq⟩ := hL2' γ ε hγ hε a Q h hg W hb hl hW gNew u' hgNewH hrobin' ξ hξ hlegal
  -- the slab
  obtain ⟨hPo, hP0⟩ := section3_first_estimate_slab Q 2 (section3Scale ε ξ) two_pos hr
  have hH1' := hH1 ⟨_, hPo⟩ rfl
  -- the slab regularity estimate
  obtain ⟨wt, hwt, hwtae, -, hwtb⟩ := hX2 Q (section3Scale ε ξ) hr hrR ⟨_, hPo⟩ rfl _ _ A B b F
    c f _ hDtop hH1'.1 hH1'.2.1 hH1'.2.2 hAc hBc hFc hbm hcm hfm hAell hBbd hAlip hFf hFhol heq
  -- local chart
  obtain ⟨hbijρ, hΨc, -, hdet, hDlip, Ψi, hΨic, hleft, hright, hDinv, hlip⟩ :=
    hL1 ε h a Q ξ hε hg hξ hlegal
  have hbij₁ := hbijρ 1 one_pos one_le_two
  rw [one_mul] at hbij₁
  -- the target
  rw [section3_first_estimate_gapSet_eq (↑W) a Q ε R h hW ξ (2 * section3Scale ε ξ),
    section3_first_estimate_gapSet_eq (↑W) a Q ε R h hW ξ (section3Scale ε ξ)]
  have hN₂o := section3LocalChart_gap_isOpen a Q ε R h (fun i => (hg.1 i).2.2.continuousOn) ξ
    (2 * section3Scale ε ξ)
  have hP₁P : {z : EuclideanSpace ℝ (Fin n) | ‖(Q z).fst‖ < 1 ∧ |(Q z).snd| < section3Scale ε ξ} ⊆
      {z : EuclideanSpace ℝ (Fin n) | ‖(Q z).fst‖ < 2 ∧ |(Q z).snd| < section3Scale ε ξ} := by
    intro z hz
    simp only [Set.mem_setOf_eq] at hz ⊢
    exact ⟨hz.1.trans one_lt_two, hz.2⟩
  exact section3_first_estimate_core hβ0 hβ1 hγ₀ hγ hCA hκ hκKL hNx hr hrR a Q hb u u'
    (abs_nonneg _) hu' hPo hP0 hP₁P hN₂o
    (section3_first_estimate_gap_mono ξ (by linarith))
    (section3_first_estimate_gap_subset hW ξ _)
    (fun x hx => hc4 _ (section3_first_estimate_gap_mem hx).1 _
      (section3_first_estimate_gap_mem hx).2)
    (hbijρ 2 two_pos le_rfl) hbij₁ hΨc hdet hDlip hΨic hleft hright hDinv hlip hH1'.2.1 hwt
    hwtae hwtb hDtop hDle hA hc6 hc7

end PaperFormalization.Internal

end
