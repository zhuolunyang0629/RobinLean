module

public import PaperFormalization.Internal.Section4IntegrabilityAverages
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.WeakGradient

import all PaperFormalization.Internal.Section4BoundsGeometry

/-! L² integrability of the literal reduced forcing F in Lemma 4.1. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal
theorem section4_memLp_F_and_fibre_averages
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
    (hDbmem : MemLp Db 2 (volume.restrict (B : Set (E (n - 1)))))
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
  ∃ F : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)),
    MemLp F 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1)))) ) ∧
    AEStronglyMeasurable F (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
    MemLp (fun t => (2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, |d t z|)) 2
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
    MemLp (fun t => (2 * ε)⁻¹ •
      (∫ z in Set.Ioo (-ε) ε, d t z • c t z)) 2
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))) ∧
    (∀ t ∈ (B : Set (EuclideanSpace ℝ (Fin (n - 1)))),
      IntegrableOn (fun z => |d t z|) (Set.Ioo (-ε) ε) →
      IntegrableOn (fun z => d t z • c t z) (Set.Ioo (-ε) ε) →
      ‖(2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, d t z • c t z)‖ ≤
        2 * (M 0 + M 1) * ε * R *
          ((2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, |d t z|))) ∧
    (∀ t, F t = -((2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε, d t z • c t z)) - e t • Db t) := by
  intro δ X V d p c e s T tr
  let μB : Measure (E (n - 1)) := volume.restrict (Metric.ball 0 R)
  have : IsFiniteMeasure (volume.restrict (B : Set (E (n - 1)))) := by
    rw [hB]
    exact isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hDV' : MemLp DV 2 (volume.restrict
      {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε}) := by
    rw [← hY]
    exact hDV
  have havg := memLp_vertical_abs_and_cross_averages Q hR hε hc₂ σ M hM h hgeom hNorm DV hDV'
  have hAvgAbs : MemLp
      (fun t : E (n - 1) => (2 * ε)⁻¹ *
        (∫ z in Set.Ioo (-ε) ε,
          |(Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd|))
      2 (volume.restrict (B : Set (E (n - 1)))) := by
    simpa [hB] using havg.1
  have hAvgCross : MemLp
      (fun t : E (n - 1) => (2 * ε)⁻¹ •
        (∫ z in Set.Ioo (-ε) ε,
          (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd •
            c t z))
      2 (volume.restrict (B : Set (E (n - 1)))) := by
    simpa [hB, c, section4BoundsCrossTerm] using havg.2
  have hjet : ∀ i, (h i).val 0 = 0 ∧
      HasFDerivAt (h i).val (0 : E (n - 1) →L[ℝ] ℝ) 0 :=
    fun i => ⟨(hgeom.1 i).1, (hgeom.1 i).2.1⟩
  let eBound : ℝ := (2 * c₂ + μ) * R ^ 2
  have hval0 : ContinuousOn (fun t : E (n - 1) => (h 0).val t) (Metric.ball 0 R) :=
    (h 0).property.continuousOn
  have hval1 : ContinuousOn (fun t : E (n - 1) => (h 1).val t) (Metric.ball 0 R) :=
    (h 1).property.continuousOn
  have hnormsq : ContinuousOn (fun t : E (n - 1) => ‖t‖ ^ 2) (Metric.ball 0 R) :=
    (continuous_norm.continuousOn).pow 2
  have hecont : ContinuousOn
      (fun t : E (n - 1) => (h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2)
      (Metric.ball 0 R) := by
    exact (hval0.sub hval1).sub (continuousOn_const.mul hnormsq)
  have heSM : AEStronglyMeasurable
      (fun t : E (n - 1) => (h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2)
      (volume.restrict (B : Set (E (n - 1)))) := by
    rw [hB]
    exact hecont.aestronglyMeasurable Metric.isOpen_ball.measurableSet
  have heBound : ∀ t ∈ Metric.ball 0 R,
      ‖(h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2‖ ≤ eBound := by
    intro t ht
    have htNorm : ‖t‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using ht
    have hq : ‖t‖ ^ 2 ≤ R ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg t) htNorm.le 2
    have hv0 := section3_graph_value_quadratic_bound hgeom hc₂ (i := 0) ht
    have hv1 := section3_graph_value_quadratic_bound hgeom hc₂ (i := 1) ht
    have hv0lo := (abs_le.mp hv0).1
    have hv0hi := (abs_le.mp hv0).2
    have hv1lo := (abs_le.mp hv1).1
    have hv1hi := (abs_le.mp hv1).2
    have hval : |(h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2| ≤
        (2 * c₂ + μ) * ‖t‖ ^ 2 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg ‖t‖]
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (2 * c₂ + μ) * ‖t‖ ^ 2 := hval
      _ ≤ eBound := by
        dsimp [eBound]
        exact mul_le_mul_of_nonneg_left hq (by positivity)
  have hEtop : MemLp
      (fun t : E (n - 1) => (h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2)
      ∞ (volume.restrict (B : Set (E (n - 1)))) := by
    apply MemLp.of_bound heSM eBound
    filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with t ht
    exact heBound t (by simpa [hB] using ht)
  have hEdb : MemLp
      (fun t : E (n - 1) => ((h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2) • Db t)
      2 (volume.restrict (B : Set (E (n - 1)))) := hEtop.smul hDbmem
  let F : E (n - 1) → E (n - 1) := fun t =>
    -((2 * ε)⁻¹ • (∫ z in Set.Ioo (-ε) ε,
      (Q (DV (Q.symm (WithLp.toLp 2 (t, z))))).snd • c t z)) -
      ((h 0).val t - (h 1).val t - μ * ‖t‖ ^ 2) • Db t
  have hFmem : MemLp F 2 (volume.restrict (B : Set (E (n - 1)))) := by
    apply MemLp.of_eval_piLp
    intro i
    have hcoord := (hAvgCross.eval_piLp i).neg.sub (hEdb.eval_piLp i)
    simpa only [F, PiLp.sub_apply, PiLp.neg_apply, Pi.neg_def, Pi.sub_def] using hcoord
  refine ⟨F, hFmem, hFmem.aestronglyMeasurable, ?_, ?_, ?_, ?_⟩
  · simpa [hB] using hAvgAbs
  · exact hAvgCross
  · intro t ht hAbs hVec
    have ht' : t ∈ Metric.ball 0 R := by simpa [hB] using ht
    have hVec' : IntegrableOn
        (fun z => d t z • section4BoundsCrossTerm ε h t z) (Set.Ioo (-ε) ε) := by
      simpa only [section4BoundsCrossTerm, c] using hVec
    have hbound := normalized_cross_average_bound hε σ M hM h hNorm hjet ht' d hAbs hVec'
    simpa only [section4BoundsCrossTerm, c] using hbound
  · intro t
    rfl

end PaperFormalization.Internal

end
