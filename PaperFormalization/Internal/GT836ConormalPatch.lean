module

public import PaperFormalization.Internal.GT836ConormalCoordPatchStatement
public import PaperFormalization.Internal.GT836ConormalPatchBounds
public import PaperFormalization.Internal.GT836ConormalCoverFlux
public import PaperFormalization.Internal.GT836ConormalCoverChart
public import PaperFormalization.Internal.GT836ConormalCoverChartPackage
public import PaperFormalization.Internal.GT836FlatEquation
public import PaperFormalization.Internal.GT836BoundaryJet
public import PaperFormalization.Internal.GT836FlatEstimate

/-! # Local conormal estimate: the coordinate boundary patch

`gt836_v10_coordinate_patch`: the shrunk conormal chart package, then the boundary jet, the flat conormal equation, the flat conormal estimate, and transfer back. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators
open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

theorem gt836_v10_coordinate_patch : gt836_v10_coordinate_patch_statement := by
  intro hGT n hn j β hβ0 hβ1 R M hR hM
  obtain ⟨s, L, lam, K, hs, hsR, hL, hlam, hK, hpkg⟩ :=
    gt836_v10_chart_package n j β hβ0 hβ1 R M hR hM
  obtain ⟨Cb, hCb, hV10⟩ := gt836_flat_conormal_estimate hGT n hn j β hβ0 hβ1 s lam K hs hlam hK
  have hβr : (0 : ℝ) ≤ β := NNReal.coe_nonneg β
  have hLb : 0 < L ^ (β : ℝ) := Real.rpow_pos_of_pos hL _
  have hLb1 : 0 < L ^ (1 + (β : ℝ)) := Real.rpow_pos_of_pos hL _
  obtain ⟨c1, hc1, hc1d⟩ : ∃ c1 : ℝ, 1 ≤ c1 ∧ c1 = (1 + M) + (M + (1 + M) * L ^ (β : ℝ)) :=
    ⟨_, by nlinarith [mul_pos (by linarith : (0:ℝ) < 1 + M) hLb], rfl⟩
  obtain ⟨cT, hcT, hcTd⟩ : ∃ cT : ℝ, 0 < cT ∧ cT = 1 + L + L ^ (1 + (β : ℝ)) + L :=
    ⟨_, by positivity, rfl⟩
  refine ⟨s / (16 * L), cT * Cb * c1, by positivity, by positivity, ?_⟩
  intro E P W b hb0 hbC hbP hbN hiff u q G hqc N hN hqN htest S
  dsimp only at hpkg
  obtain ⟨D, Ψ, χ, hDR, hbij, hχΨ, hΨχ, hΨC, hχC, hDΨ, hDχ, hLip, hHol, hΨ0, hχ0, hside, hjet,
    hell, hAK, hmix⟩ := hpkg b hb0 hbC hbP hbN
  obtain ⟨hqs, hqh⟩ := gt836_v10_patch_q_bounds β q hN hqN
  obtain ⟨hDb, hDbh⟩ := gt836_v10_patch_b_bounds β hM.le b hbN
  have hcj : Continuous fun z : E => z j := PiLp.continuous_apply 2 _ j
  let Hs : TopologicalSpace.Opens E := ⟨{y ∈ Metric.ball (0 : E) s | 0 < y j},
    Metric.isOpen_ball.inter (isOpen_lt continuous_const hcj)⟩
  have hs4 : Metric.ball (0 : E) s ⊆ Metric.ball (0 : E) (4 * R) :=
    Metric.ball_subset_ball (by linarith)
  have h04 := gt836_flat_conormal_equation n j s R L hs hsR hL Hs W b D Ψ χ rfl hbC hbP hiff hDR hbij
    hχΨ hΨχ hΨC hχC hDΨ hDχ hside hjet u q (hqc.mono (Set.inter_subset_inter_right _ hDR))
    (fun ψ h1 h2 h3 => htest ψ h1 h2 (h3.trans hDR))
  obtain ⟨hwg, hUL, hDUL, hid⟩ := h04
  have hΨmaps : Set.MapsTo Ψ (Metric.ball (0 : E) s) (D : Set E) := hbij.mapsTo
  have hPsiLip := gt836_v10_patch_psi_lip hΨC hDΨ
  obtain ⟨hqc', hqb⟩ := gt836_v10_flux_bound (S := {y ∈ Metric.ball (0 : E) s | y j = 0})
    (W := (W : Set E)) (R := 4 * R) j β hL.le hM.le hN W.isOpen b Ψ q hiff
    (fun y hy => hDR (hΨmaps hy.1)) (fun y hy => ((hside y hy.1).2).1 hy.2)
    (fun y hy y' hy' => hPsiLip y hy.1 y' hy'.1) (hΨC.continuousOn.mono (fun y hy => hy.1))
    hqc hqs hqh (fun y hy => hDb y (hs4 hy.1)) (fun y hy y' hy' => hDbh y (hs4 hy.1) y' (hs4 hy'.1))
    ((hbC.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).mono (fun y hy => hs4 hy.1))
  have hN' : 0 ≤ N * c1 := mul_nonneg hN (by linarith)
  have hqb' : (⨆ x : {y ∈ Metric.ball (0 : E) s | y j = 0},
      ENNReal.ofReal |q (Ψ x) * Real.sqrt (1 + ‖fderiv ℝ b x‖ ^ 2)|) +
      eHolderNorm β (fun x : {y ∈ Metric.ball (0 : E) s | y j = 0} =>
        q (Ψ x) * Real.sqrt (1 + ‖fderiv ℝ b x‖ ^ 2)) ≤ ENNReal.ofReal (N * c1) := by
    refine hqb.trans (le_of_eq ?_)
    rw [hc1d]; congr 1; ring
  obtain ⟨V, hV, hVC, hVae, hVb⟩ := hV10 Hs
    (fun i k y => |LinearMap.det (fderiv ℝ Ψ y).toLinearMap| *
      ∑ l : Fin n, ((fderiv ℝ χ (Ψ y)) (PiLp.single 2 l (1 : ℝ))) i *
        ((fderiv ℝ χ (Ψ y)) (PiLp.single 2 l (1 : ℝ))) k)
    (fun y => (u.val.fst : E → ℝ) (Ψ y))
    (fun y => (ContinuousLinearMap.adjoint (fderiv ℝ Ψ y)) (u.val.snd (Ψ y)))
    (fun y => q (Ψ y) * Real.sqrt (1 + ‖fderiv ℝ b y‖ ^ 2)) rfl hell hAK
    (fun y hy => ⟨(gt836_chart_boundary_jet n j s R hs (by linarith) b D Ψ χ hbC hbP hbij hχΨ hΨC
      hχC hjet y hy.1 hy.2).2, fun i hi => hmix y hy.1 hy.2 i hi⟩)
    hwg hUL hDUL hqc' (N * c1) hN' hqb' hid
  have hside' : ∀ x ∈ (D : Set E), x ∈ (W : Set E) → 0 < χ x j := fun x hx hxW =>
    (gt836_v04b_mem_iff hiff hDR hΨχ hside
      (fun x hx => gt836_v04b_chi_mem_ball hbij hχΨ hx) hx).1 hxW
  have hX : eLpNorm (fun y => (u.val.fst : E → ℝ) (Ψ y)) ∞ (volume.restrict (Hs : Set E)) ≤
      eLpNorm (u.val.fst : E → ℝ) ∞ (volume.restrict ((W : Set E) ∩ Metric.ball (0 : E) (4 * R))) :=
    gt836_v10_eLpNorm_top_comp_le (H := (Hs : Set E)) (T := (W : Set E) ∩ Metric.ball (0 : E) (4 * R))
      (χ := χ) Hs.isOpen.measurableSet (W.isOpen.inter Metric.isOpen_ball).measurableSet
      (u.val.fst : E → ℝ)
      (fun y hy => ⟨(gt836_v04b_mem_iff hiff hDR hΨχ hside
        (fun x hx => gt836_v04b_chi_mem_ball hbij hχΨ hx) (hΨmaps hy.1)).2
          (by rw [hχΨ y hy.1]; exact hy.2), hDR (hΨmaps hy.1)⟩)
      (fun y hy => hχΨ y hy.1)
      ((hχC.differentiableOn one_ne_zero).mono (by rintro _ ⟨y, hy, rfl⟩; exact hΨmaps hy.1))
      hUL.aestronglyMeasurable
  obtain ⟨v, hv, hvC, hvae, hvb⟩ := gt836_v10_transfer β hβ0 j hs hL W.isOpen D.isOpen hΨmaps hΨχ
    hΨC hχC hLip hDχ hHol hΨ0 hχ0 hside' (u.val.fst : E → ℝ) V hV hVC hVae _ hVb
  refine ⟨v, hv, hvC, hvae, ?_⟩
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal c1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hc1
  refine hvb.trans ?_
  rw [hcTd]
  have hK : ENNReal.ofReal Cb * (eLpNorm (fun y => (u.val.fst : E → ℝ) (Ψ y)) ∞
      (volume.restrict (Hs : Set E)) + ENNReal.ofReal (N * c1)) ≤ ENNReal.ofReal Cb *
      (ENNReal.ofReal c1 * (eLpNorm (u.val.fst : E → ℝ) ∞
        (volume.restrict ((W : Set E) ∩ Metric.ball (0 : E) (4 * R))) + ENNReal.ofReal N)) := by
    refine mul_le_mul' le_rfl ?_
    calc _ = eLpNorm (fun y => (u.val.fst : E → ℝ) (Ψ y)) ∞ (volume.restrict (Hs : Set E)) +
          ENNReal.ofReal c1 * ENNReal.ofReal N := by rw [ENNReal.ofReal_mul hN, mul_comm]
      _ ≤ ENNReal.ofReal c1 * eLpNorm (u.val.fst : E → ℝ) ∞
          (volume.restrict ((W : Set E) ∩ Metric.ball (0 : E) (4 * R))) +
          ENNReal.ofReal c1 * ENNReal.ofReal N :=
        add_le_add (hX.trans (le_mul_of_one_le_left' h1)) le_rfl
      _ = _ := by rw [mul_add]
  calc _ ≤ ENNReal.ofReal (1 + L + L ^ (1 + (β : ℝ)) + L) * (ENNReal.ofReal Cb * (ENNReal.ofReal c1 *
        (eLpNorm (u.val.fst : E → ℝ) ∞
          (volume.restrict ((W : Set E) ∩ Metric.ball (0 : E) (4 * R))) + ENNReal.ofReal N))) :=
        mul_le_mul' le_rfl hK
    _ = _ := by
        rw [← hcTd, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hcT.le]
        ring


end PaperFormalization.Internal

end
