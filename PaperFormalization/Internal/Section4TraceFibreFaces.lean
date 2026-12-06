module

public import PaperFormalization.Internal.GraphAreaFaceIntegrals
public import PaperFormalization.Frozen.Section2BoundaryTraceCharacterization
public import PaperFormalization.Internal.Section4TraceFibreStability

/-! # Section 4 trace fibres: Faces

Face pullbacks preserve all Lp classes and contract the extended Lp seminorm. The same
measure domination transports boundary a.e. identities and trace convergence.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology ContDiff NNReal ENNReal
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

theorem section4_faceParam_map_volume_le_boundary {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R c₁ c₂ : ℝ) (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (hW : W = section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    (i : Fin 2) :
    Measure.map (graphAreaParam a Q (if i = 0 then ε / 2 else -ε / 2) (h i).val)
        (volume.restrict (Metric.ball 0 R)) ≤
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier W) := by
  have hweight : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R) ≤
      (volume.restrict (Metric.ball 0 R)).withDensity
        (fun t => ENNReal.ofReal (graphAreaJacobian (h i).val t)) := by
    calc
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R) =
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)).withDensity (fun _ => (1 : ℝ≥0∞)) :=
        withDensity_one.symm
      _ ≤ _ := withDensity_mono (Filter.Eventually.of_forall fun t =>
        (by simpa only [ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal (one_le_graphAreaJacobian (h i).val t)))
  calc
    _ ≤ Measure.map (graphAreaParam a Q (if i = 0 then ε / 2 else -ε / 2) (h i).val)
        ((volume.restrict (Metric.ball 0 R)).withDensity
          (fun t => ENNReal.ofReal (graphAreaJacobian (h i).val t))) :=
      by
        have hΦ := (graphAreaParam_continuousOn a Q (if i = 0 then ε / 2 else -ε / 2) (hgeom.1 i).2.2.continuousOn).aemeasurable (μ := volume)
          Metric.isOpen_ball.measurableSet
        apply Measure.le_iff.mpr
        intro s hs
        rw [Measure.map_apply_of_aemeasurable hΦ hs,
          Measure.map_apply_of_aemeasurable
            (hΦ.mono_ac (withDensity_absolutelyContinuous _ _)) hs]
        exact hweight _
    _ = _ := (section4_faceMeasure_eq_map a Q ε R c₁ c₂ hε hc₁ h hgeom W hW i).symm
    _ ≤ _ := Measure.restrict_mono_set _ inter_subset_right

theorem section4_memLp_face_pullback {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R c₁ c₂ : ℝ) (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (hW : W = section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    (i : Fin 2) {p : ℝ≥0∞} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f p ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier W))) :
    MemLp (fun t => f (a + Q.symm (WithLp.toLp 2
      (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))) p
      (volume.restrict (Metric.ball 0 R)) := by
  exact (hf.mono_measure
    (section4_faceParam_map_volume_le_boundary a Q ε R c₁ c₂ hε hc₁ h hgeom W hW i)).comp_of_map
      ((graphAreaParam_continuousOn a Q (if i = 0 then ε / 2 else -ε / 2) (hgeom.1 i).2.2.continuousOn).aemeasurable
        Metric.isOpen_ball.measurableSet)


theorem section4_eLpNorm_face_pullback_le {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R c₁ c₂ : ℝ) (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (hW : W = section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    (i : Fin 2) {p : ℝ≥0∞} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier W))) :
    eLpNorm (fun t => f (a + Q.symm (WithLp.toLp 2
      (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))) p
      (volume.restrict (Metric.ball 0 R)) ≤
    eLpNorm f p ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier W)) := by
  have hm := section4_faceParam_map_volume_le_boundary a Q ε R c₁ c₂ hε hc₁ h hgeom W hW i
  have hΦ := (graphAreaParam_continuousOn a Q (if i = 0 then ε / 2 else -ε / 2) (hgeom.1 i).2.2.continuousOn).aemeasurable (μ := volume)
    Metric.isOpen_ball.measurableSet
  exact (eLpNorm_map_measure (p := p) (hf.mono_measure hm) hΦ).ge.trans
    (eLpNorm_mono_measure f hm)

theorem section4_ae_face_pullback_of_ae_boundary {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R c₁ c₂ : ℝ) (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (W : Set (EuclideanSpace ℝ (Fin n)))
    (hW : W = section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    (i : Fin 2) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfg : f =ᵐ[((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier W))] g) :
    (fun t => f (a + Q.symm (WithLp.toLp 2
      (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))) =ᵐ[
      volume.restrict (Metric.ball 0 R)]
    (fun t => g (a + Q.symm (WithLp.toLp 2
      (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))) := by
  have hm := section4_faceParam_map_volume_le_boundary a Q ε R c₁ c₂ hε hc₁ h hgeom W hW i
  have hΦ := (graphAreaParam_continuousOn a Q (if i = 0 then ε / 2 else -ε / 2) (hgeom.1 i).2.2.continuousOn).aemeasurable (μ := volume)
    Metric.isOpen_ball.measurableSet
  exact (hfg.filter_mono (ae_mono hm)).comp_tendsto (Measure.tendsto_ae_map hΦ)

theorem section4_memLp_trace_face {n : ℕ} (hn : 2 ≤ n)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R c₁ c₂ : ℝ) (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) =
      section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    (u : PaperFormalization.Sobolev.h1_subspace W) (i : Fin 2) :
    MemLp (fun t => Section2.boundary_trace n hn W hb hl u
      (a + Q.symm (WithLp.toLp 2
        (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))) 2
      (volume.restrict (Metric.ball 0 R)) :=
  section4_memLp_face_pullback a Q ε R c₁ c₂ hε hc₁ h hgeom W hW i
    (Lp.memLp (Section2.boundary_trace n hn W hb hl u))

theorem section4_trace_face_tendsto {n : ℕ} (hn : 2 ≤ n)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R c₁ c₂ : ℝ) (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) =
      section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    (u : PaperFormalization.Sobolev.h1_subspace W)
    (U : ℕ → PaperFormalization.Sobolev.h1_subspace W)
    (hU : Tendsto U atTop (𝓝 u)) (i : Fin 2) :
    Tendsto (fun k => (eLpNorm (fun t =>
      Section2.boundary_trace n hn W hb hl (U k)
        (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t))) -
      Section2.boundary_trace n hn W hb hl u
        (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))) 2
      (volume.restrict (Metric.ball 0 R))).toReal) atTop (𝓝 0) := by
  let T := Section2.boundary_trace n hn W hb hl
  have hlim : Tendsto (fun k => (eLpNorm (fun x => T (U k) x - T u x) 2
      ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set _)))).toReal) atTop (𝓝 0) := by
    exact section4TraceFibre_tendsto_eLpNorm_sub_toReal_of_tendsto_Lp_two ((T.continuous.tendsto u).comp hU)
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _ hlim
  intro k
  have hmem := (Lp.memLp (T (U k))).sub (Lp.memLp (T u))
  exact ENNReal.toReal_mono hmem.eLpNorm_ne_top
    (section4_eLpNorm_face_pullback_le a Q ε R c₁ c₂ hε hc₁ h hgeom W hW i
      hmem.aestronglyMeasurable)

end PaperFormalization.Internal

end
