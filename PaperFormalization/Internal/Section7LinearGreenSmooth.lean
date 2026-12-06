module

public import PaperFormalization.Internal.Section7LinearBallGreen
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith

/-! # Section 7, Lemma 7.3 (smooth part): Green identities for the Lemma 7.3 phases

For smooth compactly supported `φ` and centres `c i` with `(c i)_j = 0`, unit balls `B_1(c i)` with disjoint closures
inside `B_5(0)`:
`∫_{B_5 \ closure(B_1(c 0) ∪ B_1(c 1))} ∂_j φ = ∫_{∂B_5} φ x_j/5 - Σ_i ∫_{∂B_1(c i)} φ x_j` and
`∫_{B_1(c i)} ∂_j φ = ∫_{∂B_1(c i)} φ x_j`, all surface integrals for the Euclidean Hausdorff measure. -/

set_option autoImplicit false

public section

open MeasureTheory Set Metric

namespace PaperFormalization.Internal

/-- Gauss–Green on a unit ball centred on `{x_j = 0}`. -/
theorem section7_linear_green_smooth_ball {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    {c : EuclideanSpace ℝ (Fin n)} (hc : c j = 0) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    ∫ x in ball c 1, fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) =
      ∫ x, φ x * x j ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (EuclideanSpace ℝ (Fin n))).restrict (sphere c 1) := by
  rw [section7_linear_ball_green n hn j c 1 one_pos φ hφ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hc, sub_zero, div_one]

/-- Closed and open unit balls agree up to a null set. -/
theorem section7_linear_closedBall_ae_eq {n : ℕ} (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin n)) :
    closedBall c 1 =ᵐ[volume] ball c 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · rw [closedBall_diff_ball]
    exact Measure.addHaar_sphere volume c 1
  · rw [diff_eq_empty.2 ball_subset_closedBall, measure_empty]

/-- Volume decomposition of the matrix region. -/
theorem section7_linear_matrix_integral {n : ℕ} (hn : 2 ≤ n) {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B) (c : Fin 2 → EuclideanSpace ℝ (Fin n))
    (hsub : ∀ i, closedBall (c i) 1 ⊆ B) (hdisj : Disjoint (closedBall (c 0) 1) (closedBall (c 1) 1))
    {G : EuclideanSpace ℝ (Fin n) → ℝ} (hG : IntegrableOn G B) :
    ∫ x in B \ closure (ball (c 0) 1 ∪ ball (c 1) 1), G x =
      (∫ x in B, G x) - ∑ i : Fin 2, ∫ x in ball (c i) 1, G x := by
  have hcl : closure (ball (c 0) 1 ∪ ball (c 1) 1) = closedBall (c 0) 1 ∪ closedBall (c 1) 1 := by
    rw [closure_union, closure_ball _ one_ne_zero, closure_ball _ one_ne_zero]
  rw [hcl]
  have hKsub : closedBall (c 0) 1 ∪ closedBall (c 1) 1 ⊆ B := union_subset (hsub 0) (hsub 1)
  have hKm : MeasurableSet (closedBall (c 0) 1 ∪ closedBall (c 1) 1) :=
    measurableSet_closedBall.union measurableSet_closedBall
  have hsplit := setIntegral_union (μ := volume) (f := G) (disjoint_sdiff_self_left)
    hKm (hG.mono_set diff_subset) (hG.mono_set hKsub)
  rw [sdiff_union_of_subset hKsub] at hsplit
  have hK := setIntegral_union (μ := volume) (f := G) hdisj measurableSet_closedBall
    (hG.mono_set (hsub 0)) (hG.mono_set (hsub 1))
  rw [setIntegral_congr_set (section7_linear_closedBall_ae_eq hn (c 0)),
    setIntegral_congr_set (section7_linear_closedBall_ae_eq hn (c 1))] at hK
  simp only [Fin.sum_univ_two]
  linarith

end PaperFormalization.Internal

end
