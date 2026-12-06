module

public import PaperFormalization.Internal.Section4TraceFibreFaces
public import PaperFormalization.Internal.Section4TraceFibreStability
public import PaperFormalization.Internal.Section4TraceFibreCoordinates
public import PaperFormalization.Internal.Section4TraceFibreTransport
public import PaperFormalization.Internal.H1SmoothDensity
public import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-! # Section 4 trace fibres: Smooth

Ambient smooth compactly supported representatives identify both fibre endpoints with the
chosen trace. The project density theorem supplies approximating H1 sequences in exactly
this smooth class.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology ContDiff NNReal ENNReal
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

theorem section4_trace_fibre_endpoints_of_smooth {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (W Y : TopologicalSpace.Opens (E n))
    (hb : Bornology.IsBounded (W : Set (E n)))
    (hl : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (hW : (W : Set _) = section4FlatteningAnchorW a Q ε R h)
    (hY : (Y : Set _) = section4FlatteningAnchorY Q ε R)
    (u : PaperFormalization.Sobolev.h1_subspace W)
    (f : E n → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (huf : (u.val.fst : E n → ℝ) =ᵐ[volume.restrict W] f) :
    ∀ᵐ t ∂volume.restrict (Metric.ball (0 : E (n - 1)) R),
      ∀ w : ℝ → ℝ,
        w =ᵐ[volume.restrict (Ioo (-ε) ε)]
          (fun z => u.val.fst (section4FlatteningAnchorX ε h a Q
            (Q.symm (WithLp.toLp 2 (t, z))))) →
        ContinuousOn w (Icc (-ε) ε) →
        w ε = Section2.boundary_trace n hn W hb hl u
          (a + Q.symm (WithLp.toLp 2 (t, ε / 2 + (h 0).val t))) ∧
        w (-ε) = Section2.boundary_trace n hn W hb hl u
          (a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + (h 1).val t))) := by
  let X := section4FlatteningAnchorX ε h a Q
  have hX : AEMeasurable X (volume.restrict Y) := by
    apply ContinuousOn.aemeasurable _ Y.isOpen.measurableSet
    rw [hY]
    exact (section4FlatteningAnchor_map_contDiffOn hn hε hR hc₁ hc₂ h hgeom a Q).continuousOn
  have hbulk : (fun y => u.val.fst (X y)) =ᵐ[volume.restrict Y] (fun y => f (X y)) := by
    exact (exists_section4_anchor_map_volume_le_smul hn hε hR hc₁ hc₂ h hgeom a Q W Y hW hY).elim
      fun C hmap => ((Measure.absolutelyContinuous_of_le_smul hmap).ae_eq huf).comp_tendsto
        (Measure.tendsto_ae_map hX)
  have hbulk' : (fun y => u.val.fst (X y)) =ᵐ[volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}] (fun y => f (X y)) := by
    rw [hY] at hbulk
    exact hbulk
  have hfibre := section4_ae_fibre_eq_of_ae_cylinder Q R ε hbulk'
  have hT := (Section2.boundary_trace_characterization n hn W hb hl
    (Section2.boundary_trace n hn W hb hl)).mpr rfl f hf hfc u huf
  have hface (i : Fin 2) := section4_ae_face_pullback_of_ae_boundary a Q ε R c₁ c₂ hε hc₁
    h hgeom W hW i hT
  filter_upwards [hfibre, hface 0, hface 1] with t ht htop hbottom
  intro w hw hc
  have heq := section4TraceFibre_interval_continuous_representative_unique hε hc
    ((hf.continuous.comp (continuous_section4FlatteningAnchorX_fibre ε h a Q t)).continuousOn)
    (hw.trans ht)
  have htopmem : ε ∈ Icc (-ε) ε := ⟨by linarith only [hε], le_rfl⟩
  have hbottommem : -ε ∈ Icc (-ε) ε := ⟨le_rfl, by linarith only [hε]⟩
  constructor
  · calc
      w ε = f (X (Q.symm (WithLp.toLp 2 (t, ε)))) := heq htopmem
      _ = _ := (congrArg f (section4FlatteningAnchorX_top hε h a Q t)).trans htop.symm
  · calc
      w (-ε) = f (X (Q.symm (WithLp.toLp 2 (t, -ε)))) := heq hbottommem
      _ = _ := (congrArg f (section4FlatteningAnchorX_bottom ε h a Q t)).trans hbottom.symm

theorem section4TraceFibre_exists_smooth_h1_sequence_tendsto
    {n : ℕ} {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (u : PaperFormalization.Sobolev.h1_subspace W) :
    ∃ (U : ℕ → PaperFormalization.Sobolev.h1_subspace W)
      (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      Tendsto U atTop (𝓝 u) ∧ ∀ k,
        ContDiff ℝ ∞ (f k) ∧ HasCompactSupport (f k) ∧
        ((U k).val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict W] f k := by
  classical
  exact (exists_denseRange_linearMap_testFunction_h1_subspace hb hl).elim fun e he => by
    obtain ⟨U, hUr, hU⟩ := mem_closure_iff_seq_limit.mp (he.2.2 u)
    choose φ hφ using hUr
    refine ⟨U, fun k => φ k, hU, ?_⟩
    intro k
    refine ⟨(φ k).contDiff, (φ k).hasCompactSupport, ?_⟩
    rw [← hφ k]
    exact (he.1 (φ k)).1

end PaperFormalization.Internal

end
