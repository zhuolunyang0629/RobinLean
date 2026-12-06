module

public import PaperFormalization.Internal.Section4FibreIntegrability
public import PaperFormalization.Internal.Section4BoundsGeometry
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

import all PaperFormalization.Internal.Section4BoundsGeometry

/-! Almost every vertical fibre has integrable absolute vertical derivative and cross-term. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal
private theorem ae_integrable_vertical_component
    {n : ℕ} (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {R ε : ℝ} (_hR : 0 < R) (_hε : 0 < ε)
    (DV : E n → E n)
    (hDV : MemLp DV 2 (volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε})) :
    ∀ᵐ t ∂(volume.restrict (Metric.ball (0 : E (n - 1)) R)),
      IntegrableOn (fun z : ℝ => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd)
        (Set.Ioo (-ε) ε) := by
  let B : Set (E (n - 1)) := Metric.ball 0 R
  let I : Set ℝ := Set.Ioo (-ε) ε
  let C : Set (E (n - 1) × ℝ) := B ×ˢ I
  let μB : Measure (E (n - 1)) := volume.restrict B
  let μI : Measure ℝ := volume.restrict I
  let e := fibreCoordinateEquiv Q
  have hB : MeasurableSet B := by dsimp [B]; exact Metric.isOpen_ball.measurableSet
  have hI : MeasurableSet I := by dsimp [I]; exact measurableSet_Ioo
  have hC : MeasurableSet C := hB.prod hI
  have hDV' : MemLp DV 2 (volume.restrict (e ⁻¹' C)) := by
    rw [fibreCylinder_preimage Q R ε]
    exact hDV
  have hDV0 : MemLp (fun p : E (n - 1) × ℝ => DV (e.symm p)) 2
      (((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)).restrict C) := by
    exact (memLp_fibreCoordinateEquiv_iff Q hC
      (fun p : E (n - 1) × ℝ => DV (e.symm p))).2 (by
        simpa [Function.comp_def, e] using hDV')
  have hDVprod : MemLp (fun p : E (n - 1) × ℝ => DV (e.symm p)) 2
      (μB.prod μI) := by
    rw [Measure.prod_restrict]
    exact hDV0
  have hQDVprod : MemLp (fun p : E (n - 1) × ℝ => Q (DV (e.symm p))) 2
      (μB.prod μI) :=
    hDVprod.continuousLinearMap_comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  have hDprod : MemLp (fun p : E (n - 1) × ℝ => (Q (DV (e.symm p))).snd) 2
      (μB.prod μI) := hQDVprod.prodLp_snd
  have : IsFiniteMeasure μB := by
    dsimp [μB]
    exact isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have : IsFiniteMeasure μI := by
    dsimp [μI, I]
    infer_instance
  have hDint : Integrable
      (fun p : E (n - 1) × ℝ => (Q (DV (e.symm p))).snd) (μB.prod μI) :=
    hDprod.integrable (by norm_num)
  have hDfib : ∀ᵐ t ∂μB,
      Integrable (fun z : ℝ => (Q (DV (e.symm (t, z)))).snd) μI := by
    simpa [Function.comp_def] using hDint.prod_right_ae
  simpa [IntegrableOn, μB, μI, I, e, fibreCoordinateEquiv] using hDfib

theorem section4_ae_integrable_d_and_cross
    {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) (hγ : 0 < γ)
    (M : Fin 2 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (R : ℝ) (hR : 0 < R) (σ : ℝ≥0) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (ε : ℝ) (hε : 0 < ε) (μ c₁ c₂ : ℝ) (hμ : 0 < μ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (hNorm : ∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i))
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    (W : TopologicalSpace.Opens (E n))
    (hb : Bornology.IsBounded (W : Set (E n)))
    (hl : Geometry.has_lipschitz_boundary W)
    (_hW : (W : Set (E n)) = Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    (g : Fin 2 → E (n - 1) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    (_hsol : Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R γ
      (fun i => (h i).val) g u)
    (Y : TopologicalSpace.Opens (E n))
    (hY : (Y : Set (E n)) = {y | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε})
    (DV : E n → E n)
    (hDV : MemLp DV 2 (volume.restrict (Y : Set (E n))))
    (B : TopologicalSpace.Opens (E (n - 1)))
    (hB : (B : Set (E (n - 1))) = Metric.ball 0 R)
    (b : E (n - 1) → ℝ) (Db : E (n - 1) → E (n - 1))
    (_hbmem : MemLp b 2 (volume.restrict (B : Set (E (n - 1)))))
    (_hDbmem : MemLp Db 2 (volume.restrict (B : Set (E (n - 1)))))
    (_hbaseweak : Sobolev.has_weak_gradient_on B b Db) :
  let δ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => ε + (h 0).val t - (h 1).val t
  let X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => a + Q.symm (WithLp.toLp 2
    ((Q y).fst, -ε / 2 + (h 1).val (Q y).fst + δ (Q y).fst * ((Q y).snd + ε) / (2 * ε)))
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun y => u.val.fst (X y)
  let d : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → ℝ := fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd
  let p : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin (n - 1)) := fun t z => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).fst
  let c : EuclideanSpace ℝ (Fin (n - 1)) → ℝ → EuclideanSpace ℝ (Fin (n - 1)) := fun t z =>
    (-2 * ε) • gradient (h 1).val t -
      (z + ε) • (gradient (h 0).val t - gradient (h 1).val t)
  let e : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => (h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2
  let s : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t => Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)
  let T := Section2.boundary_trace n hn W hb hl
  let tr : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t => T u
    (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + (h i).val t)))
  ∀ᵐ t ∂volume.restrict (B : Set (E (n - 1))),
    IntegrableOn (fun z => |d t z|) (Set.Ioo (-ε) ε) ∧
    IntegrableOn (fun z => d t z • c t z) (Set.Ioo (-ε) ε) := by
  intro δ X V d p c e s T tr
  have hjet : ∀ i, (h i).val 0 = 0 ∧
      HasFDerivAt (h i).val (0 : E (n - 1) →L[ℝ] ℝ) 0 :=
    fun i => ⟨(hgeom.1 i).1, (hgeom.1 i).2.1⟩
  have hDV' : MemLp DV 2 (volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) := by
    rw [← hY]
    exact hDV
  have hfib := ae_integrable_vertical_component Q hR hε DV hDV'
  have hfibB : ∀ᵐ t ∂volume.restrict (B : Set (E (n - 1))),
      IntegrableOn (fun z : ℝ => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd)
        (Set.Ioo (-ε) ε) := by
    simpa [hB] using hfib
  filter_upwards [hfibB, ae_restrict_mem B.isOpen.measurableSet] with t ht htball
  have htD : Integrable (fun z : ℝ => (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd)
      (volume.restrict (Set.Ioo (-ε) ε)) := by
    simpa [IntegrableOn] using ht
  have htAbs : Integrable (fun z : ℝ => |(Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd|)
      (volume.restrict (Set.Ioo (-ε) ε)) := htD.abs
  have hccont : Continuous (fun z : ℝ =>
      (-2 * ε) • gradient (h 1).val t -
        (z + ε) • (gradient (h 0).val t - gradient (h 1).val t)) := by fun_prop
  let K : ℝ := 2 * (M 0 + M 1) * ε * ‖t‖
  have hcbound : ∀ᵐ z ∂volume.restrict (Set.Ioo (-ε) ε),
      ‖(-2 * ε) • gradient (h 1).val t -
        (z + ε) • (gradient (h 0).val t - gradient (h 1).val t)‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have htBall : t ∈ Metric.ball 0 R := by simpa only [hB] using htball
    simpa only [section4BoundsCrossTerm, K] using
      (section4_bounds_cross_term_bound (t := t) (ε := ε) (z := z)
        σ M hM h hNorm hjet htBall ⟨hz.1.le, hz.2.le⟩)
  have htc : Integrable (fun z : ℝ =>
      (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd •
        ((-2 * ε) • gradient (h 1).val t -
          (z + ε) • (gradient (h 0).val t - gradient (h 1).val t)))
      (volume.restrict (Set.Ioo (-ε) ε)) := by
    exact htD.smul_bdd K (by simpa using hccont.aestronglyMeasurable) hcbound
  constructor
  · simpa only [IntegrableOn, d] using htAbs
  · simpa only [IntegrableOn, d, c] using htc

end PaperFormalization.Internal

end
