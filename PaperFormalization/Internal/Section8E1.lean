module

public import PaperFormalization.Internal.Section8E1Patch
public import PaperFormalization.Internal.Section8E1Bridge
public import PaperFormalization.Internal.Section3FirstEstimateCore
public import PaperFormalization.Internal.Section3FirstEstimateData
public import PaperFormalization.Internal.Section3SlabRegularity
public import PaperFormalization.Internal.Section3LocalChart
public import PaperFormalization.Internal.Section3PatchGeometry
public import PaperFormalization.Internal.Section3LocalChartMaps
import PaperFormalization.Internal.NormCharacterization
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Section 8: the first estimate (`s8_first_estimate_statement`), conditional on the Neumann form identity

`section8_first_estimate_of_nodes` proves `s8_first_estimate_of_nodes_statement`
(the Neumann form identity → the first estimate). Pattern: the constant-γ `section3_first_estimate_of_neumann_form`, reusing
`section3_slab_regularity`, `section3_local_chart`, `section3_patch_geometry` and the one-centre
assembly `section3_first_estimate_core` verbatim (the latter with `γ := γ₀`). Step 1 is redone with
`Γᵢ(0)`: the subtracted affine function `cΓ + A xₙ` solves the Robin data at the origin, so the
new data vanish at `0` (not at `ξ`), the affine correction is exactly `A xₙ` around the
Robin-weighted centre `cΓ`, and the datum change costs `C r |A| ≤ C J / γ₀` because the datum patch
contains `0`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3
open PaperFormalization.Internal.A52

/-- **the first estimate from the Neumann form identity** (`s8_first_estimate_of_nodes_statement`). -/
theorem section8_first_estimate_of_nodes : s8_first_estimate_of_nodes_statement := by
  intro hNF hDong27 n hn β hβ0 hβ1 γ₀ Λ R c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨ν, K₂, hν, hK₂, hL2'⟩ := hNF n hn β hβ0 hβ1 γ₀ Λ R c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨Nx, hNx, hX2⟩ := section3_slab_regularity hDong27 n hn β hβ0 hβ1 ν K₂ R hν hK₂ hR
  obtain ⟨κ, KL, hκ, hκKL, hL1⟩ := section3_local_chart n hn R c₁ c₂ hR hc₁ hc₂
  obtain ⟨κ₁, κ₂, hκ₁, -, hD1⟩ := section3_patch_geometry (n - 1) R c₁ c₂ hR hc₁ hc₂
  obtain ⟨CA, hCAdef⟩ : ∃ CA : ℝ,
      CA = 7 + (4 + 36 * c₂) / γ₀ + 5 * (c₂ + |Λ| + |Λ| * c₂) / γ₀ := ⟨_, rfl⟩
  have hCA : 0 < CA := by rw [hCAdef]; positivity
  have hKL : 0 < KL := hκ.trans_le hκKL
  refine ⟨(KL ^ (β : ℝ) * KL + KL ^ 4 + 3 * KL) *
      (Nx * (2 * CA + KL / κ * (1 + CA * (R / 2) * CA + CA))) + 3 * (CA / γ₀ * CA),
    by positivity, ?_⟩
  intro ε hε _hεR a Q h hg W hb hl hW Γ g u hΓ hgH hrobin x₀ hx₀
  dsimp only
  intro hlegal
  have hξ : (Q (x₀ - a)).fst ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
    obtain ⟨-, hx₀R, -, -, -⟩ := hx₀
    rwa [Metric.mem_ball, dist_zero_right]
  generalize (Q (x₀ - a)).fst = ξ at hξ hlegal ⊢
  obtain ⟨hr, hξr, hε16, hrR, hball, h0S, hballS, hpt⟩ := hD1 ε h ξ hε hg hξ hlegal
  -- the constant `CA`
  have h0R : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  have hΛ : 0 ≤ Λ := (hγ₀.trans_le ((hΓ 0).1 0 h0R).1).le.trans ((hΓ 0).1 0 h0R).2
  rw [abs_of_nonneg hΛ] at hCAdef
  have hv1 : 0 ≤ (4 + 36 * c₂) / γ₀ := by positivity
  have hv2 : 0 ≤ 5 * (c₂ + Λ + Λ * c₂) / γ₀ := by positivity
  have hC7 : 7 ≤ CA := by rw [hCAdef]; linarith
  have hCV : (4 + 36 * c₂) / γ₀ ≤ CA := by rw [hCAdef]; linarith
  have hCK : 5 * (c₂ + Λ + Λ * c₂) / γ₀ ≤ CA := by rw [hCAdef]; linarith
  have hC1 : 1 ≤ CA := by linarith
  -- Step 1 data at the origin: slope `A`, Robin-weighted centre `cΓ`
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (g 0 0 - g 1 0) / (ε + Γ 0 0 + Γ 1 0) := ⟨_, rfl⟩
  obtain ⟨hden, hAΔ⟩ := section8E1_slope_le hR hγ₀ hΓ hε hAdef
  have hAD : A * (ε + Γ 0 0 + Γ 1 0) = g 0 0 - g 1 0 := by
    rw [hAdef, div_mul_cancel₀ _ hden.ne']
  set cΓ : ℝ := ((Γ 1 0 + ε / 2) * g 0 0 + (Γ 0 0 + ε / 2) * g 1 0) / (ε + Γ 0 0 + Γ 1 0)
    with hcΓ
  have hBD : cΓ * (ε + Γ 0 0 + Γ 1 0) = (Γ 1 0 + ε / 2) * g 0 0 + (Γ 0 0 + ε / 2) * g 1 0 := by
    rw [hcΓ, div_mul_cancel₀ _ hden.ne']
  set gt : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t =>
    g i t - cΓ - A * ((if i = 0 then ε / 2 else -ε / 2) + h i t) -
      Γ i t * ((if i = 0 then A else -A) / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) with hgtdef
  have hgt : ∀ i t, gt i t = g i t - cΓ - A * ((if i = 0 then ε / 2 else -ε / 2) + h i t) -
      Γ i t * ((if i = 0 then A else -A) / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) :=
    fun _ _ => rfl
  have hzero : ∀ i, gt i 0 = 0 := fun i => (hgt i 0).trans (section8E1_datum_zero hg hden hAD hBD i)
  -- the variable affine bridge: subtract `cΓ + A xₙ`
  obtain ⟨u', gNew, hu', hgNew, hrobin'⟩ := section8E1_affine_bridge hn hε hγ₀ hR hc₁ h hg a Q W
    hb hl hW Γ g u hΓ hrobin cΓ A 0
  have hagree : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      gNew i t = gt i t := by
    intro i t ht
    rw [hgNew i t ht, hgt]
    simp only [section5AffineBridgeNormal, inner_zero_left, neg_zero, zero_add, zero_sub, sub_zero]
  have hgNewH : ∀ i, section3HolderNorm β (Metric.ball 0 R) (gNew i) < (⊤ : ℝ≥0∞) := by
    intro i
    rw [section3_first_estimate_holderNorm_congr β (hagree i)]
    obtain ⟨-, hsemi⟩ := (section3HolderNorm_lt_top_iff β _ _).mp (hgH i)
    have hpairs := section3_first_estimate_pairs_of_holderSeminorm_le β _ (g i) _
      ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hsemi.ne).ge
    refine section8E1_holderNorm_lt_top hβ0 hβ1 hR (gt i)
      (a := (section3HolderSeminorm β (Metric.ball 0 R) (g i)).toReal) ENNReal.toReal_nonneg
      (by positivity : 0 ≤ |A| * (c₂ + Λ + Λ * c₂)) ?_
    intro t ht t' ht'
    have h1 := section8E1_datum_sub_le (g := g) hg hc₂ hγ₀ hΓ ε A cΓ i ht ht'
    have h2 := hpairs t ht t' ht'
    rw [Real.norm_eq_abs] at h2
    rw [hgt i t, hgt i t']
    linarith
  -- finiteness of G and the rescaled data bound D
  have hGfin : section3HolderSeminorm β (section3DatumPatch R ξ (4 * section3Scale ε ξ)) (g 0) +
      section3HolderSeminorm β (section3DatumPatch R ξ (4 * section3Scale ε ξ)) (g 1) ≠ ⊤ := by
    have hS : section3DatumPatch R ξ (4 * section3Scale ε ξ) ⊆ Metric.ball 0 R :=
      Set.inter_subset_left
    exact ENNReal.add_ne_top.2 ⟨(section3_first_estimate_holderSeminorm_lt_top_of_subset β hS _
      ((section3HolderNorm_lt_top_iff β _ _).1 (hgH 0)).2).ne,
      (section3_first_estimate_holderSeminorm_lt_top_of_subset β hS _
      ((section3HolderNorm_lt_top_iff β _ _).1 (hgH 1)).2).ne⟩
  have hc5 := section8E1_datum_patch hβ0 hβ1 hR hc₂ hγ₀ hg hΓ hgt hzero hAΔ hr hξr hball h0S
    hballS hC7 hCK rfl rfl
  obtain ⟨hDle, hDtop⟩ := section3_first_estimate_D_le β hr hball hagree hc5 hGfin
    ENNReal.ofReal_ne_top
  -- the Neumann form identity for (u', gNew)
  obtain ⟨A', B', b, F, c, f, hH1, hAc, hBc, hFc, hbm, hcm, hfm, hAell, hBbd, hAlip, hFf, hFhol,
    heq⟩ := hL2' ε hε a Q h hg W hb hl hW Γ gNew u' hΓ hgNewH hrobin' ξ hξ hlegal
  -- the slab
  obtain ⟨hPo, hP0⟩ := section3_first_estimate_slab Q 2 (section3Scale ε ξ) two_pos hr
  have hH1' := hH1 ⟨_, hPo⟩ rfl
  -- apply `hX2`
  obtain ⟨wt, hwt, hwtae, -, hwtb⟩ := hX2 Q (section3Scale ε ξ) hr hrR ⟨_, hPo⟩ rfl _ _ A' B' b
    F c f _ hDtop hH1'.1 hH1'.2.1 hH1'.2.2 hAc hBc hFc hbm hcm hfm hAell hBbd hAlip hFf hFhol heq
  -- apply `hL1`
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
    simp only [Set.mem_ofPred_eq] at hz ⊢
    exact ⟨hz.1.trans one_lt_two, hz.2⟩
  have hpt' : ∀ t ∈ Metric.ball ξ (2 * section3Scale ε ξ), t ∈ Metric.ball 0 R ∧
      ‖t‖ ≤ 6 * section3Scale ε ξ := fun t ht => ⟨hball ht, (hpt t ht).1⟩
  have hvert := section8E1_vertical hg hc₂ hγ₀ hε16 hAΔ hCV hpt' cΓ
  have hA' : γ₀ * |A| ≤ CA * |g 0 0 - g 1 0| := by
    have h1 : 0 ≤ γ₀ * |A| := by positivity
    have h2 : |g 0 0 - g 1 0| ≤ CA * |g 0 0 - g 1 0| := le_mul_of_one_le_left (abs_nonneg _) hC1
    linarith
  have hCA1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal CA := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hC1
  exact section3_first_estimate_core (γ := γ₀) (Δ := |g 0 0 - g 1 0|) (m := cΓ) (m₀ := cΓ)
    (A₀ := A) (B₀ := cΓ) hβ0 hβ1 hγ₀ le_rfl hCA hκ hκKL hNx hr hrR a Q hb u u'
    (abs_nonneg _) hu' hPo hP0 hP₁P hN₂o
    (section3_first_estimate_gap_mono ξ (by linarith))
    (section3_first_estimate_gap_subset hW ξ _)
    (fun x hx => hvert _ (section3_first_estimate_gap_mem hx).1 _
      (section3_first_estimate_gap_mem hx).2)
    (hbijρ 2 two_pos le_rfl) hbij₁ hΨc hdet hDlip hΨic hleft hright hDinv hlip hH1'.2.1 hwt
    hwtae hwtb hDtop hDle hA'
    ((le_of_eq (one_mul _).symm).trans (mul_le_mul' hCA1 le_self_add))
    (by rw [sub_self, abs_zero, ENNReal.ofReal_zero]; exact zero_le)

end PaperFormalization.Internal

end
