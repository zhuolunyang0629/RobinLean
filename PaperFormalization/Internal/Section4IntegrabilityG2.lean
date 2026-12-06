module

public import PaperFormalization.Internal.Section4IntegrabilityFaces
public import PaperFormalization.Internal.Section4BoundsGeometry
public import PaperFormalization.Internal.Section4FibreMeasure
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import all PaperFormalization.Internal.Section4BoundsGeometry

/-! Local integrability of the literal reduced boundary forcing G₂ in Lemma 4.1. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal
theorem section4_G₂_locallyIntegrable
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
    (hW : (W : Set (E n)) = Section3.section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R)
    (g : Fin 2 → E (n - 1) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    (hsol : Section3.section3_is_local_robin_solution n hn W hb hl a Q ε R γ
      (fun i => (h i).val) g u)
    (Y : TopologicalSpace.Opens (E n))
    (hY : (Y : Set (E n)) = {y | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε})
    (DV : E n → E n)
    (_hDV : MemLp DV 2 (volume.restrict (Y : Set (E n))))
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
  LocallyIntegrableOn
    (fun t => -γ⁻¹ * s 0 t * g 0 t - γ⁻¹ * s 1 t * g 1 t)
    (B : Set (EuclideanSpace ℝ (Fin (n - 1)))) volume := by
  intro δ X V d p c e s T tr
  apply (locallyIntegrableOn_iff B.isOpen.isLocallyClosed).2
  intro K hKB hK
  have hKBall : K ⊆ Metric.ball 0 R := by simpa [hB] using hKB
  have hG0 := section4_g_integrable_on_compact_from_robin hn ε R c₁ c₂ γ hε hc₁ hc₂
    h hgeom a Q W hb hl hW g u hsol hK hKBall (0 : Fin 2)
  have hG1 := section4_g_integrable_on_compact_from_robin hn ε R c₁ c₂ γ hε hc₁ hc₂
    h hgeom a Q W hb hl hW g u hsol hK hKBall (1 : Fin 2)
  have hjet : ∀ i, (h i).val 0 = 0 ∧
      HasFDerivAt (h i).val (0 : E (n - 1) →L[ℝ] ℝ) 0 :=
    fun i => ⟨(hgeom.1 i).1, (hgeom.1 i).2.1⟩
  have hscont (i : Fin 2) : ContinuousOn (fun t : E (n - 1) => s i t)
      (Metric.ball 0 R) := by
    have hd := (h i).property.fderiv_of_isOpen (m := (1 : WithTop ℕ∞)) Metric.isOpen_ball
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hdC : ContinuousOn (fderiv ℝ (h i).val) (Metric.ball 0 R) := hd.continuousOn
    dsimp [s]
    fun_prop
  have hsasm (i : Fin 2) : AEStronglyMeasurable (fun t : E (n - 1) => s i t)
      (volume.restrict K) :=
    (hscont i).mono hKBall |>.aestronglyMeasurable hK.measurableSet
  have hsbound (i : Fin 2) : ∀ᵐ t ∂volume.restrict K,
      ‖s i t‖ ≤ Real.sqrt (1 + M i ^ 2) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
    have hs := section4_bounds_scale_facts σ M hM h hNorm hjet (hKBall ht) i
    have hs' : s i t ≤ Real.sqrt (1 + M i ^ 2) := by
      simpa [s, section4BoundsScale] using hs.2.1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hs'
  have hG0s : Integrable (fun t : E (n - 1) => s 0 t * g 0 t)
      (volume.restrict K) := by
    have hmul := hG0.mul_bdd (hsasm 0) (hsbound 0)
    simpa [mul_comm] using hmul
  have hG1s : Integrable (fun t : E (n - 1) => s 1 t * g 1 t)
      (volume.restrict K) := by
    have hmul := hG1.mul_bdd (hsasm 1) (hsbound 1)
    simpa [mul_comm] using hmul
  have hA : Integrable (fun t : E (n - 1) => -γ⁻¹ * s 0 t * g 0 t)
      (volume.restrict K) := by
    simpa [mul_assoc] using hG0s.const_mul (-γ⁻¹)
  have hB' : Integrable (fun t : E (n - 1) => -γ⁻¹ * s 1 t * g 1 t)
      (volume.restrict K) := by
    simpa [mul_assoc] using hG1s.const_mul (-γ⁻¹)
  have hsum := hA.add hB'
  have hG₂K : Integrable
      (fun t => -γ⁻¹ * s 0 t * g 0 t - γ⁻¹ * s 1 t * g 1 t)
      (volume.restrict K) := by
    apply hsum.congr
    filter_upwards [] with t
    change (-γ⁻¹ * s 0 t * g 0 t) + (-γ⁻¹ * s 1 t * g 1 t) = _
    ring
  simpa [IntegrableOn] using hG₂K

end PaperFormalization.Internal

end
