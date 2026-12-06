module

public import PaperFormalization.Internal.Section8StepWGStatements
public import PaperFormalization.Internal.Section8StepWGBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FunProp

/-! # STEPW-G (Section 8): the continuous fibre average

For `b(t) = (2ε)⁻¹ ∫_{(-ε,ε)} V(X(t,z)) dz` (the continuous fibre average):
`|b(t)| ≤ K` on `ball 0 R₀`, and, from the fibre path sub-contract S2,
`|b(t) − b(0)| ≤ (1+Λ)/(1−2s) · K ‖t‖^{1−2s}` on `ball 0 (R₀/2)`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal

namespace PaperFormalization.Internal

open PaperFormalization

/-- The fibre average is bounded by `K`. -/
theorem section8_stepwg_avg_le {n : ℕ} {R₀ ε K : ℝ} (hε : 0 < ε)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hVbd : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ h 0 R₀, |V x| ≤ K)
    {t : EuclideanSpace ℝ (Fin (n - 1))} (hδ : 0 ≤ h 0 t - h 1 t) (ht : ‖t‖ < R₀) :
    |(2 * ε)⁻¹ * ∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))))| ≤ K :=
  section8_stepwg_fibre_avg_le hε _ fun _ hz =>
    hVbd _ (section8_stepwg_fibre_mem hε h a Q hδ ht le_rfl hz)

/-- A fibre of `V` over a point of `ball 0 (R₀/2)` is integrable. -/
theorem section8_stepwg_fibre_integrableOn {n : ℕ} {R₀ ε K : ℝ} (hε : 0 < ε)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hVd : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ h 0 (R₀ / 2), DifferentiableAt ℝ V x)
    (hVbd : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ h 0 R₀, |V x| ≤ K)
    {t : EuclideanSpace ℝ (Fin (n - 1))} (hδ : 0 ≤ h 0 t - h 1 t) (ht : ‖t‖ < R₀ / 2)
    (hR₀ : 0 < R₀) :
    IntegrableOn (fun z => V (a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))))) (Set.Ioo (-ε) ε) := by
  have hcX : Continuous (fun z : ℝ => a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε)))) := by
    refine continuous_const.add (Q.symm.continuous.comp
      ((WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk ?_)))
    fun_prop
  have hcont : ContinuousOn (fun z => V (a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))))) (Set.Ioo (-ε) ε) := by
    intro z hz
    exact (ContinuousAt.comp (x := z) (g := V) (hVd _ (section8_stepwg_fibre_mem (R₀ := R₀) hε h a Q hδ ht
      (by linarith) hz)).continuousAt hcX.continuousAt).continuousWithinAt
  have hconst : IntegrableOn (fun _ : ℝ => K) (Set.Ioo (-ε) ε) :=
    (continuousOn_const.integrableOn_Icc (a := -ε) (b := ε)).mono_set Set.Ioo_subset_Icc_self
  refine Integrable.mono' hconst (hcont.aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => ?_)
  rw [Real.norm_eq_abs]
  exact hVbd _ (section8_stepwg_fibre_mem hε h a Q hδ (by linarith) le_rfl hz)

/-- The fibre average is `(1−2s)`-Hölder at the origin (from S2). -/
theorem section8_stepwg_avg_diff (hS2 : section8_stepwg_fibre_path_statement)
    {n : ℕ} {R₀ Λ s ε K : ℝ} (hR₀ : 0 < R₀) (hΛ : 0 ≤ Λ) (hs0 : 0 ≤ s) (hs : s < 1 / 2)
    (hε : 0 < ε) (hK : 0 ≤ K) (h : Fin 2 → Section4.section4C2Graph (n - 1) R₀)
    (hdh : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      ‖fderiv ℝ (h i).val t‖ ≤ Λ)
    (hδ : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀,
      0 ≤ (h 0).val t - (h 1).val t)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hVd : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
      DifferentiableAt ℝ V x)
    (hgrad : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 (R₀ / 2),
      ‖fderiv ℝ V x‖ ≤ K * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-s))
    (hVbd : ∀ x ∈ Section3.section3GapSet Set.univ a Q ε R₀ (fun i => (h i).val) 0 R₀, |V x| ≤ K)
    {t : EuclideanSpace ℝ (Fin (n - 1))} (ht : ‖t‖ < R₀ / 2) :
    |(2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + (h 1).val t + (ε + (h 0).val t - (h 1).val t) * (z + ε) / (2 * ε))))) -
      (2 * ε)⁻¹ * (∫ z in Set.Ioo (-ε) ε, V (a + Q.symm (WithLp.toLp 2
        ((0 : EuclideanSpace ℝ (Fin (n - 1))),
          -ε / 2 + (h 1).val 0 + (ε + (h 0).val 0 - (h 1).val 0) * (z + ε) / (2 * ε)))))| ≤
      (1 + Λ) / (1 - 2 * s) * K * ‖t‖ ^ (1 - 2 * s) := by
  have h0B : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀ :=
    Metric.mem_ball_self hR₀
  have htB : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R₀ :=
    mem_ball_zero_iff.2 (by linarith)
  have hi1 := section8_stepwg_fibre_integrableOn hε (fun i => (h i).val) a Q V hVd hVbd
    (hδ t htB) ht hR₀
  have hi0 := section8_stepwg_fibre_integrableOn hε (fun i => (h i).val) a Q V hVd hVbd
    (hδ 0 h0B) (by simpa using half_pos hR₀) hR₀
  rw [← mul_sub, ← integral_sub hi1 hi0]
  exact section8_stepwg_fibre_avg_le hε _ fun z hz =>
    hS2 n R₀ Λ s ε K hR₀ hΛ hs0 hs hε hK h hdh hδ a Q V hVd hgrad t ht z hz

end PaperFormalization.Internal

end
