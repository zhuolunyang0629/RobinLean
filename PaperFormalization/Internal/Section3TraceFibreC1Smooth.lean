module

public import PaperFormalization.Internal.Section3TraceFibreC1Faces
public import PaperFormalization.Internal.Section3TraceFibreC1Coordinates
public import PaperFormalization.Internal.Section3TraceFibreC1Transport
public import PaperFormalization.Internal.Section4TraceFibreSmooth
import Mathlib.Tactic.Linarith

/-!
# C¹ trace fibres: Smooth

C¹ port of `Section4TraceFibreSmooth.section4_trace_fibre_endpoints_of_smooth`: ambient smooth
compactly supported representatives identify both fibre endpoints with the chosen trace. The
project density theorem `section4TraceFibre_exists_smooth_h1_sequence_tendsto` is reused unchanged.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology ContDiff NNReal ENNReal
open PaperFormalization.Section3

namespace PaperFormalization.Internal

theorem section3C1_trace_fibre_endpoints_of_smooth {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h)
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (W Y : TopologicalSpace.Opens (E n))
    (hb : Bornology.IsBounded (W : Set (E n)))
    (hl : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (hW : (W : Set _) = section4FlatteningW a Q ε R (h 0) (h 1))
    (hY : (Y : Set _) = section4FlatteningY Q ε R)
    (u : PaperFormalization.Sobolev.h1_subspace W)
    (f : E n → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (huf : (u.val.fst : E n → ℝ) =ᵐ[volume.restrict W] f) :
    ∀ᵐ t ∂volume.restrict (Metric.ball (0 : E (n - 1)) R),
      ∀ w : ℝ → ℝ,
        w =ᵐ[volume.restrict (Ioo (-ε) ε)]
          (fun z => u.val.fst (section4FlatteningMap ε (h 0) (h 1) a Q
            (Q.symm (WithLp.toLp 2 (t, z))))) →
        ContinuousOn w (Icc (-ε) ε) →
        w ε = Section2.boundary_trace n hn W hb hl u
          (a + Q.symm (WithLp.toLp 2 (t, ε / 2 + h 0 t))) ∧
        w (-ε) = Section2.boundary_trace n hn W hb hl u
          (a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + h 1 t))) := by
  let X := section4FlatteningMap ε (h 0) (h 1) a Q
  have hW' := hW.trans (section3C1_flatteningW_eq a Q ε R h)
  have hX : AEMeasurable X (volume.restrict Y) := by
    apply ContinuousOn.aemeasurable _ Y.isOpen.measurableSet
    rw [hY]
    exact (section3C1_anchor_map_contDiffOn h hgeom a Q).continuousOn
  have hbulk : (fun y => u.val.fst (X y)) =ᵐ[volume.restrict Y] (fun y => f (X y)) := by
    exact (exists_section3C1_anchor_map_volume_le_smul hn hε hR hc₁ hc₂ h hgeom a Q W Y hW hY).elim
      fun C hmap => ((Measure.absolutelyContinuous_of_le_smul hmap).ae_eq huf).comp_tendsto
        (Measure.tendsto_ae_map hX)
  have hbulk' : (fun y => u.val.fst (X y)) =ᵐ[volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}] (fun y => f (X y)) := by
    rw [hY] at hbulk
    exact hbulk
  have hfibre := section4_ae_fibre_eq_of_ae_cylinder Q R ε hbulk'
  have hT := (Section2.boundary_trace_characterization n hn W hb hl
    (Section2.boundary_trace n hn W hb hl)).mpr rfl f hf hfc u huf
  have hface (i : Fin 2) := section3C1_ae_face_pullback_of_ae_boundary a Q ε R c₁ c₂ hε hc₁
    h hgeom W hW' i hT
  filter_upwards [hfibre, hface 0, hface 1] with t ht htop hbottom
  intro w hw hc
  have heq := section4TraceFibre_interval_continuous_representative_unique hε hc
    ((hf.continuous.comp (continuous_section3C1FlatteningMap_fibre ε h a Q t)).continuousOn)
    (hw.trans ht)
  have htopmem : ε ∈ Icc (-ε) ε := ⟨by linarith only [hε], le_rfl⟩
  have hbottommem : -ε ∈ Icc (-ε) ε := ⟨le_rfl, by linarith only [hε]⟩
  constructor
  · calc
      w ε = f (X (Q.symm (WithLp.toLp 2 (t, ε)))) := heq htopmem
      _ = _ := (congrArg f (section3C1FlatteningMap_top hε h a Q t)).trans htop.symm
  · calc
      w (-ε) = f (X (Q.symm (WithLp.toLp 2 (t, -ε)))) := heq hbottommem
      _ = _ := (congrArg f (section3C1FlatteningMap_bottom ε h a Q t)).trans hbottom.symm

end PaperFormalization.Internal
