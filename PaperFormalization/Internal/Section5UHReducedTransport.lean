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
public import PaperFormalization.Internal.Section4TraceFibreTransport
public import PaperFormalization.Internal.WeakGradientCompMeasure
public import PaperFormalization.Internal.WeakGradientCompSmooth
public import PaperFormalization.Internal.WeakGradientBasic
public import PaperFormalization.Internal.Section4FibreMeasure
public import PaperFormalization.Internal.Section4FlatteningAnchor
public import PaperFormalization.Internal.Section4FlatteningTransport

/-! # Section 5 reduced data bounds (Lemma 5.5): Transport lemmas -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff
open PaperFormalization PaperFormalization.Section4 PaperFormalization.Sobolev

namespace PaperFormalization.Internal

theorem section5_rd_ae_fibres {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (R ε : ℝ)
    (P : E n → Prop)
    (hP : ∀ᵐ y ∂(volume.restrict {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}), P y) :
    ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : E (n - 1)) R)),
      ∀ᵐ z ∂(volume.restrict (Set.Ioo (-ε) ε)), P (Q.symm (WithLp.toLp 2 (t, z))) := by
  have hs : MeasurableSet (Metric.ball (0 : E (n - 1)) R ×ˢ Set.Ioo (-ε) ε) :=
    Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo
  have hmp := fibreCoordinateEquiv_restrict_measurePreserving Q hs
  rw [fibreCylinder_preimage] at hmp
  have h1 := (hmp.symm (fibreCoordinateEquiv Q)).quasiMeasurePreserving.ae hP
  rw [← Measure.prod_restrict] at h1
  have h2 := Measure.ae_ae_of_ae_prod h1
  filter_upwards [h2] with t ht
  filter_upwards [ht] with z hz
  simpa [fibreCoordinateEquiv] using hz

theorem section5_rd_map_le {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hW : (W : Set _) = section4FlatteningAnchorW a Q ε R h)
    (hY : (Y : Set _) = section4FlatteningAnchorY Q ε R) :
    ∃ C : ℝ≥0, Measure.map (section4FlatteningAnchorX ε h a Q) (volume.restrict Y) ≤
      (C : ℝ≥0∞) • volume.restrict W := by
  have hmaps : MapsTo (section4FlatteningAnchorX ε h a Q) Y W := by
    rw [hW, hY]
    exact section4FlatteningAnchor_map_mapsTo hn hε hR hc₁ hc₂ h hgeom a Q
  have himaps : MapsTo (section4FlatteningInv ε (h 0).val (h 1).val a Q) W Y := by
    rw [hW, hY]
    exact section4FlatteningAnchor_inv_mapsTo hn hε hR hc₁ hc₂ h hgeom a Q
  have hleft : LeftInvOn (section4FlatteningInv ε (h 0).val (h 1).val a Q)
      (section4FlatteningAnchorX ε h a Q) Y := by
    rw [hY]
    exact section4FlatteningAnchor_leftInvOn hn hε hR hc₁ hc₂ h hgeom a Q
  have hright : RightInvOn (section4FlatteningInv ε (h 0).val (h 1).val a Q)
      (section4FlatteningAnchorX ε h a Q) W := by
    rw [hW]
    exact section4FlatteningAnchor_rightInvOn hn hε hR hc₁ hc₂ h hgeom a Q
  have hX : ContDiffOn ℝ 1 (section4FlatteningAnchorX ε h a Q) Y := by
    rw [hY]
    exact (section4FlatteningAnchor_map_contDiffOn hn hε hR hc₁ hc₂ h hgeom a Q).of_le
      (by norm_num)
  have hiX : ContDiffOn ℝ 1 (section4FlatteningInv ε (h 0).val (h 1).val a Q) W := by
    rw [hW]
    exact (section4FlatteningAnchor_inv_contDiffOn hn hε hR hc₁ hc₂ h hgeom a Q).of_le
      (by norm_num)
  exact (section4FlatteningAnchor_fderiv_norm_bounds hn hε hR hc₁ hc₂ h hgeom a Q).elim
    fun L hL => exists_map_volume_restrict_le_smul W Y _ _ hmaps himaps hleft hright
      hX.continuousOn (hiX.differentiableOn one_ne_zero) L (fun x hx => hL.2 x (hW ▸ hx))

theorem section5_rd_ae_transport {d : ℕ}
    (W Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hX : ContinuousOn X Y) {C : ℝ≥0}
    (hmap : Measure.map X (volume.restrict Y) ≤ (C : ℝ≥0∞) • volume.restrict W)
    (p : EuclideanSpace ℝ (Fin d) → Prop)
    (hp : ∀ᵐ x ∂(volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))), p x) :
    ∀ᵐ y ∂(volume.restrict (Y : Set (EuclideanSpace ℝ (Fin d)))), p (X y) := by
  have hXm := hX.aemeasurable Y.isOpen.measurableSet (μ := volume)
  have hac : Measure.map X (volume.restrict (Y : Set (EuclideanSpace ℝ (Fin d)))) ≪
      volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))) :=
    Measure.absolutelyContinuous_of_le_smul hmap
  exact ae_of_ae_map hXm (hac.ae_le hp)

theorem section5_rd_DV_ae {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hW : (W : Set _) = section4FlatteningAnchorW a Q ε R h)
    (hY : (Y : Set _) = section4FlatteningAnchorY Q ε R)
    (u : ↥(Sobolev.h1_subspace W)) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hV : ContDiffOn ℝ 1 V (W : Set (EuclideanSpace ℝ (Fin n))))
    (hVu : V =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hDV : Sobolev.has_weak_gradient_on Y (fun y => u.val.fst (section4FlatteningAnchorX ε h a Q y)) DV) :
    (∀ᵐ y ∂(volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n)))),
      u.val.fst (section4FlatteningAnchorX ε h a Q y) = V (section4FlatteningAnchorX ε h a Q y)) ∧
    ∀ᵐ y ∂(volume.restrict (Y : Set (EuclideanSpace ℝ (Fin n)))),
      DV y = ContinuousLinearMap.adjoint (fderiv ℝ (section4FlatteningAnchorX ε h a Q) y)
        (gradient V (section4FlatteningAnchorX ε h a Q y)) := by
  obtain ⟨C, hmap⟩ := section5_rd_map_le hn hε hR hc₁ hc₂ h hgeom a Q W Y hW hY
  have hXc : ContinuousOn (section4FlatteningAnchorX ε h a Q) Y := by
    rw [hY]
    exact (section4FlatteningAnchor_map_contDiffOn hn hε hR hc₁ hc₂ h hgeom a Q).continuousOn
  have hflat := section4_anchor_pullback_h1 hn hε hR hc₁ hc₂ h hgeom a Q W Y hW hY u
  have hVW : ContDiffOn ℝ 1 V W := hV
  have h1 := has_weak_gradient_on_gradient_of_contDiffOn W hVW
  have h2 : Sobolev.has_weak_gradient_on W (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) (gradient V) :=
    (has_weak_gradient_on_congr_ae hVu Filter.EventuallyEq.rfl).1 h1
  have h3 := ae_eq_of_has_weak_gradient_on u.property h2
  have h4 := section5_rd_ae_transport W Y _ hXc hmap (fun x => u.val.snd x = gradient V x) h3
  have h5 := section5_rd_ae_transport W Y _ hXc hmap (fun x => (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) x = V x) (hVu.symm)
  refine ⟨by filter_upwards [h5] with y hy using hy, ?_⟩
  have h6 := ae_eq_of_has_weak_gradient_on hDV hflat.2.2
  filter_upwards [h6, h4] with y hy1 hy2
  rw [hy1, hy2]

theorem section5_rd_ae_fibre_aesm {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (R ε : ℝ)
    (g : E n → ℝ)
    (hg : AEStronglyMeasurable g
      (volume.restrict {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε})) :
    ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : E (n - 1)) R)),
      AEStronglyMeasurable (fun z => g (Q.symm (WithLp.toLp 2 (t, z))))
        (volume.restrict (Set.Ioo (-ε) ε)) := by
  have hs : MeasurableSet (Metric.ball (0 : E (n - 1)) R ×ˢ Set.Ioo (-ε) ε) :=
    Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo
  have hmp := fibreCoordinateEquiv_restrict_measurePreserving Q hs
  rw [fibreCylinder_preimage] at hmp
  have h1 := hg.comp_measurePreserving (hmp.symm (fibreCoordinateEquiv Q))
  rw [← Measure.prod_restrict] at h1
  have h2 := h1.prodMk_left
  filter_upwards [h2] with t ht
  simpa [Function.comp_def, fibreCoordinateEquiv] using ht

theorem section5_rd_dd_aesm {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (R ε : ℝ) (DV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hDV : AEStronglyMeasurable DV
      (volume.restrict {y : EuclideanSpace ℝ (Fin n) | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε})) :
    ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)),
      AEStronglyMeasurable (fun z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd)
        (volume.restrict (Set.Ioo (-ε) ε)) := by
  refine section5_rd_ae_fibre_aesm Q R ε (fun y => (Q (DV y)).snd) ?_
  have := (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).continuous.comp_aestronglyMeasurable
    (Q.continuous.comp_aestronglyMeasurable hDV)
  simpa using this

theorem section5_rd_X_mem_gap {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (y : EuclideanSpace ℝ (Fin n)) (hy : ‖(Q y).fst‖ < R / 2 ∧ |(Q y).snd| < ε) :
    section4FlatteningAnchorX ε h a Q y ∈
      Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 (R / 2) ∧
    (Q (section4FlatteningAnchorX ε h a Q y - a)).fst = (Q y).fst := by
  have hmem : section4FlatteningAnchorX ε h a Q y ∈ section4FlatteningAnchorW a Q ε R h :=
    section4FlatteningAnchor_map_mapsTo hn hε hR hc₁ hc₂ h hgeom a Q
      (show y ∈ section4FlatteningAnchorY Q ε R from ⟨by linarith [hy.1], hy.2⟩)
  have hfst : (Q (section4FlatteningAnchorX ε h a Q y - a)).fst = (Q y).fst := by
    rw [← section4FlatteningMap_eq_anchorX]
    simp [section4FlatteningMap]
  refine ⟨?_, hfst⟩
  obtain ⟨-, h1, h2, h3, -⟩ := hmem
  refine ⟨trivial, h1, h2, h3, ?_⟩
  rw [hfst, sub_zero]
  exact hy.1

end PaperFormalization.Internal
