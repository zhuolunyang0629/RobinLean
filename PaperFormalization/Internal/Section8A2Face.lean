module

public import PaperFormalization.Internal.Section8A2C1Tests
public import PaperFormalization.Internal.Section5UHVerticalLayerTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Set
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.DefEqTransformations

/-! # Section 8, the vertical bound: the variable weak Robin identity for the layer test functions

Copies of `section5_vd_face_sum` / `section5_vd_face_weak` for `A52.s8LocalSol`: the face term of face `i` is
`∫ Γᵢ(t)⁻¹ (v(pᵢ t) − gᵢ t) φ(t) √(1 + |∇hᵢ|²) dt` (the coefficient `Γᵢ(t)⁻¹` is absorbed into the test function
before the γ-free face-term lemma `section5_vd_face_term` is applied). -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff Interval

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3
open PaperFormalization.Internal.A52

variable {n : ℕ}

/-- The variable Robin face sum for a test function equal to `φ` on face `i` and vanishing on the other face. -/
theorem section8_a2v_face_sum (hn : 2 ≤ n) {ε R c₁ c₂ : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hgeom : section3_graph_geometry R c₁ c₂ h)
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))}
    {hl : Geometry.has_lipschitz_boundary W}
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R)
    (Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContinuousOn v (closure (W : Set (EuclideanSpace ℝ (Fin n))) ∩
      {x | ‖(Q (x - a)).fst‖ < R / 2}))
    (hvu : v =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (i : Fin 2) {t₀ : EuclideanSpace ℝ (Fin (n - 1))} {ρ : ℝ} (hρ : 0 < ρ) (hball : ‖t₀‖ + ρ < R / 2)
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΨp : ∀ t, Ψ (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) = φ t)
    (hΨρ : ∀ t, ρ < dist t t₀ → φ t = 0)
    (hΨo : ∀ j, j ≠ i → ∀ x ∈ section3Graph a Q ε R h j, Ψ x = 0) :
    (∑ j : Fin 2, ∫ x, (Γ j (Q (x - a)).fst)⁻¹ *
        ((Section2.boundary_trace n hn W hb hl u x - g j (Q (x - a)).fst) * Ψ x)
      ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (section3Graph a Q ε R h j ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))) =
      ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, (Γ i t)⁻¹ *
        ((v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t) * φ t *
          Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) := by
  have hcp : ∀ t : EuclideanSpace ℝ (Fin (n - 1)),
      (Q (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) - a)).fst = t := by
    intro t
    rw [section5_vd_chart_point]
    rfl
  have hfi := section5_vd_face_term (hb := hb) (hl := hl) hn hε hc₁ hgeom hW u hv hvu i (t₀ := t₀) hρ hball
    (Ψ := fun x => (Γ i (Q (x - a)).fst)⁻¹ * Ψ x)
    (fun t ht => by
      show (Γ i (Q (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) - a)).fst)⁻¹ *
        Ψ (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) = 0
      rw [hΨp, hΨρ t ht, mul_zero]) (g i)
  have hleft : ∫ x, (Γ i (Q (x - a)).fst)⁻¹ *
        ((Section2.boundary_trace n hn W hb hl u x - g i (Q (x - a)).fst) * Ψ x)
      ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ x, (Section2.boundary_trace n hn W hb hl u x - g i (Q (x - a)).fst) *
        ((Γ i (Q (x - a)).fst)⁻¹ * Ψ x)
      ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) := by
    congr 1
    funext x
    ring
  have hface : ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      (v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t) *
        ((Γ i (Q (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)) - a)).fst)⁻¹ *
          Ψ (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)))) *
        Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2) =
      ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, (Γ i t)⁻¹ *
        ((v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t) * φ t *
          Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_ball fun t _ => ?_
    rw [hcp t, hΨp t]
    ring
  have h0 : ∀ j ∈ (Finset.univ : Finset (Fin 2)), j ≠ i →
      ∫ x, (Γ j (Q (x - a)).fst)⁻¹ * ((Section2.boundary_trace n hn W hb hl u x - g j (Q (x - a)).fst) * Ψ x)
        ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (section3Graph a Q ε R h j ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
    intro j _ hj
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hΨo j hj x hx.1, mul_zero, mul_zero]
  rw [Finset.sum_eq_single i h0 (fun h' => absurd (Finset.mem_univ i) h')]
  exact hleft.trans (hfi.trans hface)

/-- The variable weak Robin identity for the layer test function. -/
theorem section8_a2v_face_weak (hn : 2 ≤ n) {ε R c₁ c₂ : ℝ} (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁)
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hgeom : section3_graph_geometry R c₁ c₂ h)
    {a : EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)}
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n)))}
    {hl : Geometry.has_lipschitz_boundary W}
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R)
    {Γ g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    {u : ↥(Sobolev.h1_subspace W)}
    (hsol : s8LocalSol n hn W hb hl a Q ε R Γ h g u)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContinuousOn v (closure (W : Set (EuclideanSpace ℝ (Fin n))) ∩
      {x | ‖(Q (x - a)).fst‖ < R / 2}))
    (hvu : v =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (i : Fin 2) {t₀ : EuclideanSpace ℝ (Fin (n - 1))}
    {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {ρ δ : ℝ}
    (hφc : ContDiff ℝ 1 φ) (hφs : tsupport φ ⊆ Metric.closedBall t₀ ρ)
    (hρ : 0 < ρ) (hρball : ‖t₀‖ + 2 * ρ < R / 2) (hδ : 0 < δ) (hδε : δ < ε / 4) :
    IntegrableOn (fun x => fderiv ℝ (fun x => φ (Q (x - a)).fst * section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
        ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)))) x (u.val.snd x))
      (W : Set (EuclideanSpace ℝ (Fin n))) ∧
    (∫ x, fderiv ℝ (fun x => φ (Q (x - a)).fst * section5VdLayer δ ((if i = 0 then (1 : ℝ) else -1) *
        ((Q (x - a)).snd - ((if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)))) x (u.val.snd x)
        ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) +
      ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, (Γ i t)⁻¹ *
        ((v (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t))) - g i t) * φ t *
          Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2)) = 0 := by
  have hcb : ∀ r, r ≤ 2 * ρ → Metric.closedBall t₀ r ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (R / 2) := by
    intro r hr t ht
    rw [Metric.mem_closedBall, dist_eq_norm] at ht
    rw [mem_ball_zero_iff]
    have := norm_sub_norm_le t t₀
    linarith
  have hφ2 : tsupport φ ⊆ Metric.ball 0 (R / 2) := hφs.trans (hcb ρ (by linarith))
  have hφsR : tsupport φ ⊆ Metric.ball 0 R := hφ2.trans (Metric.ball_subset_ball (by linarith))
  have hΨc := section5_vd_test_contDiff a Q (c := if i = 0 then ε / 2 else -ε / 2)
    (ς := if i = 0 then (1 : ℝ) else -1) (hgeom.1 i).2.2 hφc (section5VdLayer_contDiff δ) hφsR
  have hΨcs := section5_vd_layer_hasCompactSupport a Q hε hδ hgeom i hφsR
  obtain ⟨hint1, -, hid⟩ := section8_a2v_c1_tests n hn W hb hl a Q ε R Γ h g u hsol _ hΨc hΨcs
    (section5_vd_layer_collar (ε := ε) (δ := δ) hR i hφ2)
  refine ⟨hint1, ?_⟩
  have hsum := section8_a2v_face_sum (hb := hb) (hl := hl) (t₀ := t₀) hn hε hc₁ hgeom hW Γ g u hv hvu i hρ
    (by linarith) (section5_vd_layer_face_value hδ a Q h i φ)
    (fun t ht => image_eq_zero_of_notMem_tsupport fun h' => by
      have := hφs h'; rw [Metric.mem_closedBall] at this; linarith)
    (fun j hj x hx => section5_vd_face_other_zero hδ hδε hc₁ hgeom i j hj hx)
  rw [← hsum]
  exact hid

end PaperFormalization.Internal

end
