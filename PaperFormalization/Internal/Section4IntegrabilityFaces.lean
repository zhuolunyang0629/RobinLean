module

public import PaperFormalization.Internal.GraphAreaFaceIntegrals
public import PaperFormalization.Internal.CompactSmoothCutoff
public import PaperFormalization.Internal.LipschitzBoundaryMeasure
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-! The local Robin relation forces compact-subset integrability of each boundary datum. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal
theorem section4_g_integrable_on_compact_from_robin
    {n : ℕ} (hn : 2 ≤ n) (ε R c₁ c₂ γ : ℝ)
    (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) =
      section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (u : ↥(Sobolev.h1_subspace W))
    (hsol : section3_is_local_robin_solution n hn W hb hl a Q ε R γ
      (fun i => (h i).val) g u)
    {K : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hK : IsCompact K) (hKB : K ⊆ Metric.ball 0 R) (i : Fin 2) :
    IntegrableOn (g i) K volume := by
  let H : Measure (EuclideanSpace ℝ (Fin n)) :=
    Measure.euclideanHausdorffMeasure (n - 1)
  let σ : Measure (EuclideanSpace ℝ (Fin n)) :=
    H.restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  let face : Fin 2 → Measure (EuclideanSpace ℝ (Fin n)) := fun j =>
    H.restrict (section3Graph a Q ε R (fun j => (h j).val) j ∩
      frontier (W : Set (EuclideanSpace ℝ (Fin n))))
  let T := Section2.boundary_trace n hn W hb hl
  let χset : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  obtain ⟨χ, hχcd, _hχcompact, hχsupport, hχone, hχrange, _hχgrad⟩ :=
    exists_contDiff_compact_cutoff_of_isCompact (U := χset) hK hKB
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => χ ((Q (x - a)).fst)
  have hψcd : ContDiff ℝ ∞ ψ := by
    dsimp [ψ]
    exact hχcd.comp ((WithLp.fstL 2 ℝ _ _).contDiff.comp
      (Q.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hψrim : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖(Q (x - a)).fst‖ = R → ψ x = 0 := by
    intro x hx
    dsimp [ψ]
    apply image_eq_zero_of_notMem_tsupport
    intro hxs
    have hball : (Q (x - a)).fst ∈ Metric.ball 0 R := hχsupport hxs
    have hnorm : ‖(Q (x - a)).fst‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using hball
    linarith
  have : IsFiniteMeasure σ := by
    dsimp [σ, H]
    exact isFiniteMeasure_restrict.mpr
      (euclideanHausdorffMeasure_frontier_lt_top_of_has_lipschitz_boundary hb hl).ne
  have hTmem : MemLp (T u) 2 σ := Lp.memLp (T u)
  have hTint : Integrable (fun x => T u x) σ := by
    exact hTmem.integrable (by norm_num)
  have hfacele : face i ≤ σ := by
    dsimp [face, σ]
    exact Measure.restrict_mono_set _ Set.inter_subset_right
  have hTface : Integrable (fun x => T u x) (face i) :=
    hTint.mono_measure hfacele
  have hψsm : AEStronglyMeasurable ψ (face i) := hψcd.continuous.aestronglyMeasurable
  have hψbound : ∀ᵐ x ∂face i, ‖ψ x‖ ≤ 1 := by
    filter_upwards [] with x
    dsimp [ψ]
    rw [abs_of_nonneg (hχrange _).1]
    exact (hχrange _).2
  have hTψ : Integrable (fun x => T u x * ψ x) (face i) :=
    hTface.mul_bdd hψsm hψbound
  have htest := hsol ψ hψcd hψrim
  have hRobin : Integrable
      (fun x => (T u x - g i (Q (x - a)).fst) * ψ x) (face i) := htest.2.1 i
  have hsub : Integrable
      (fun x => T u x * ψ x -
        ((T u x - g i (Q (x - a)).fst) * ψ x)) (face i) := hTψ.sub hRobin
  have hGψ : Integrable (fun x => g i (Q (x - a)).fst * ψ x) (face i) := by
    apply hsub.congr
    filter_upwards [] with x
    ring
  let μB : Measure (EuclideanSpace ℝ (Fin (n - 1))) := volume.restrict (Metric.ball 0 R)
  let weight : EuclideanSpace ℝ (Fin (n - 1)) → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (graphAreaJacobian (h i).val t)
  let μarea : Measure (EuclideanSpace ℝ (Fin (n - 1))) := μB.withDensity weight
  let Φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) :=
    graphAreaParam a Q (if i = 0 then ε / 2 else -ε / 2) (h i).val
  have hfaceMap : face i = Measure.map Φ μarea := by
    dsimp [face, H, μarea, μB, weight, Φ]
    exact section4_faceMeasure_eq_map a Q ε R c₁ c₂ hε hc₁ h hgeom
      (W : Set (EuclideanSpace ℝ (Fin n))) hW i
  have hΦcont : ContinuousOn Φ (Metric.ball 0 R) := by
    dsimp [Φ]
    exact graphAreaParam_continuousOn a Q _ (hgeom.1 i).2.2.continuousOn
  have hΦmeas : AEMeasurable Φ μarea := by
    have hm : AEMeasurable Φ μB := hΦcont.aemeasurable Metric.isOpen_ball.measurableSet
    exact hm.mono_ac (withDensity_absolutelyContinuous μB weight)
  have hGψmap : Integrable
      (fun x => g i (Q (x - a)).fst * ψ x) (Measure.map Φ μarea) := by
    simpa [hfaceMap] using hGψ
  have hparam : Integrable (fun t => g i t * χ t) μarea := by
    have hcomp := (integrable_map_measure
      (hGψmap.aestronglyMeasurable) hΦmeas).mp hGψmap
    change Integrable (fun t => g i t * χ t) μarea
    convert hcomp using 1
    funext t
    simp only [Function.comp_apply, ψ, Φ, graphAreaParam,
        add_sub_cancel_left, Q.apply_symm_apply, WithLp.toLp_fst]
  have hweightMeas : Measurable weight := by
    dsimp [weight]
    exact (measurable_graphAreaJacobian (h i).val).ennreal_ofReal
  have hweightOne (t : EuclideanSpace ℝ (Fin (n - 1))) : 1 ≤ weight t := by
    dsimp [weight, graphAreaJacobian]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.one_le_sqrt]
    nlinarith [sq_nonneg ‖fderiv ℝ (h i).val t‖]
  have hμbasele : μB ≤ μarea := by
    apply Measure.le_iff.2
    intro A hA
    rw [withDensity_apply weight hA]
    calc
      μB A = ∫⁻ x in A, (1 : ℝ≥0∞) ∂μB := by simp
      _ ≤ ∫⁻ x in A, weight x ∂μB :=
        setLIntegral_mono hweightMeas (fun x _ => hweightOne x)
  have hμKle : volume.restrict K ≤ μarea :=
    (Measure.restrict_mono_set volume hKB).trans hμbasele
  have hparamK : Integrable (fun t => g i t * χ t) (volume.restrict K) :=
    hparam.mono_measure hμKle
  have hχonK : ∀ t ∈ K, χ t = 1 := by
    intro t ht
    exact hχone.self_of_nhdsSet ht
  have hEq : (fun t => g i t * χ t) =ᵐ[volume.restrict K] fun t => g i t := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
    rw [hχonK t ht]
    ring
  have hgK : Integrable (g i) (volume.restrict K) := hparamK.congr hEq
  simpa [IntegrableOn] using hgK

end PaperFormalization.Internal

end
