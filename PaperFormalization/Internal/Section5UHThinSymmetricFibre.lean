module

public import PaperFormalization.Internal.Section5UHThinSymmetricNorms
public import PaperFormalization.Internal.Section5UHReducedPointwise
public import PaperFormalization.Internal.Section5UHReflection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

/-! # Section 5 (Lemma 5.5): the vertical average `b` — continuity, bound and oddness -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-! ### the vertical average `b` -/

theorem section5_ts_b_continuousOn {n : ℕ} {R c₁ c₂ ε K : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hVc : ContinuousOn V (section3GapSet Set.univ a Q ε R h 0 R))
    (hVbd : ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 R, |V x| ≤ K) :
    ContinuousOn (fun t => (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))))) (Metric.ball 0 R) := by
  have hh : ∀ i, ContinuousOn (h i) (Metric.ball 0 R) := fun i => (hg.1 i).2.2.continuousOn
  refine continuousOn_const.mul ?_
  refine continuousOn_of_dominated (bound := fun _ => K) ?_ ?_ (integrable_const K) ?_
  · intro t ht
    have hcz : ContinuousOn (fun z => V (a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))))) (Set.Ioo (-ε) ε) :=
      hVc.comp (section5_ts_Xz_continuous a Q h t).continuousOn
        (fun z hz => (section5_ts_X_mem hε hc₁ a Q hg (mem_ball_zero_iff.1 ht) hz _ rfl).2.2)
    exact hcz.aestronglyMeasurable measurableSet_Ioo
  · intro t ht
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun z hz => ?_)
    rw [Real.norm_eq_abs]
    exact hVbd _ (section5_ts_X_mem hε hc₁ a Q hg (mem_ball_zero_iff.1 ht) hz _ rfl).2.2
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun z hz => ?_)
    exact hVc.comp (section5_ts_X_continuousOn a Q hh)
      (fun t ht => (section5_ts_X_mem hε hc₁ a Q hg (mem_ball_zero_iff.1 ht) hz _ rfl).2.2)

theorem section5_ts_b_le {n : ℕ} {R c₁ c₂ ε K : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hVbd : ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 R, |V x| ≤ K)
    (t : EuclideanSpace ℝ (Fin (n - 1))) (ht : t ∈ Metric.ball 0 R) :
    |(2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))))| ≤ K := by
  have := section5_rd_avg_le hε (fun z => V (a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε)))))
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun z hz => by
      rw [Real.norm_eq_abs]
      exact hVbd _ (section5_ts_X_mem hε hc₁ a Q hg (mem_ball_zero_iff.1 ht) hz _ rfl).2.2))
  rwa [smul_eq_mul, Real.norm_eq_abs] at this

theorem section5_ts_b_odd {n : ℕ} {R c₁ c₂ ε : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (j : Fin (n - 1))
    (heven : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      h i (t - (2 * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)))) = h i t)
    (hodd : ∀ x ∈ section3GapSet Set.univ a Q ε R h 0 R,
      V (a + Q.symm (WithLp.toLp 2
        ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) •
          (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))), (Q (x - a)).snd))) = -V x)
    (t : EuclideanSpace ℝ (Fin (n - 1))) (ht : t ∈ Metric.ball 0 R) :
    (2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
      (section5ReflE j t, -ε / 2 + h 1 (section5ReflE j t) +
        (ε + h 0 (section5ReflE j t) - h 1 (section5ReflE j t)) * (z + ε) / (2 * ε)))) =
      -((2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))))) := by
  rw [section5ReflE_apply, heven 0 t ht, heven 1 t ht, ← mul_neg, ← integral_neg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo (fun z hz => ?_)
  obtain ⟨hfst, hsnd, hmem⟩ := section5_ts_X_mem hε hc₁ a Q hg (mem_ball_zero_iff.1 ht) hz _ rfl
  have := hodd _ hmem
  rw [hfst, hsnd] at this
  exact this

end PaperFormalization.Internal
