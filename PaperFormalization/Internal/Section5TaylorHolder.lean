module

public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

open scoped NNReal ENNReal ContDiff Topology BigOperators

theorem section5_taylor_holder : ∀ (d : ℕ) (R K : ℝ) (β : ℝ≥0)
    (g : EuclideanSpace ℝ (Fin d) → ℝ), 0 < R → 0 ≤ K →
  ContDiffOn ℝ 1 g (Metric.ball 0 R) →
  Section3.section3HolderSeminorm β (Metric.ball 0 R) (fderiv ℝ g) ≤ ENNReal.ofReal K →
  ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
    |g t - g 0 - (fderiv ℝ g 0) t| ≤ K * ‖t‖ ^ (1 + (β : ℝ)) := by
  intro d R K β g hR hK hcont hseminorm t ht
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 R
  let f : B → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun x => fderiv ℝ g x
  have hnorm : eHolderNorm β f ≤ ENNReal.ofReal K := by
    simpa [f, B, Section3.section3HolderSeminorm] using hseminorm
  have hfinite : eHolderNorm β f < ⊤ := by
    exact lt_of_le_of_lt hnorm (ENNReal.ofReal_lt_top)
  have hmem : MemHolder β f := eHolderNorm_lt_top.mp hfinite
  have hconst : nnHolderNorm β f ≤ Real.toNNReal K := by
    have hle : (nnHolderNorm β f : ℝ≥0∞) ≤ ENNReal.ofReal K :=
      (coe_nnHolderNorm_le_eHolderNorm).trans hnorm
    rw [← Real.coe_toNNReal K hK, ENNReal.ofReal_coe_nnreal] at hle
    exact ENNReal.coe_le_coe.mp hle
  have hholderSubtype : HolderWith (Real.toNNReal K) β f := hmem.holderWith.mono hconst
  have hholder : HolderOnWith (Real.toNNReal K) β (fderiv ℝ g) B := by
    have h := HolderWith.restrict_iff.mp hholderSubtype
    simpa [f, B] using h
  have hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ B := by
    simp [B, Metric.mem_ball, hR]
  have hseg : segment ℝ (0 : EuclideanSpace ℝ (Fin d)) t ⊆ B :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin d)) R).segment_subset hzero ht
  have hdiff : ∀ x ∈ segment ℝ (0 : EuclideanSpace ℝ (Fin d)) t,
      DifferentiableAt ℝ g x := by
    intro x hx
    exact (hcont.differentiableOn_one x (hseg hx)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hseg hx))
  have hderbound : ∀ x ∈ segment ℝ (0 : EuclideanSpace ℝ (Fin d)) t,
      ‖fderiv ℝ g x - fderiv ℝ g 0‖ ≤ K * ‖t‖ ^ (β : ℝ) := by
    intro x hx
    have hxball := hseg hx
    have hdist := hholder.dist_le hxball hzero
    have hxnorm : ‖x‖ ≤ ‖t‖ := by
      simpa using norm_sub_le_of_mem_segment hx
    have hxpow : ‖x‖ ^ (β : ℝ) ≤ ‖t‖ ^ (β : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg x) hxnorm β.coe_nonneg
    calc
      ‖fderiv ℝ g x - fderiv ℝ g 0‖ ≤
          (Real.toNNReal K : ℝ) * ‖x‖ ^ (β : ℝ) := by
        simpa [dist_eq_norm] using hdist
      _ = K * ‖x‖ ^ (β : ℝ) := by rw [Real.coe_toNNReal K hK]
      _ ≤ K * ‖t‖ ^ (β : ℝ) := mul_le_mul_of_nonneg_left hxpow hK
  have hTaylor :
      ‖g t - g 0 - (fderiv ℝ g 0) (t - 0)‖ ≤ K * ‖t‖ ^ (β : ℝ) * ‖t - 0‖ := by
    simpa using
      (convex_segment (0 : EuclideanSpace ℝ (Fin d)) t).norm_image_sub_le_of_norm_fderiv_le'
        hdiff hderbound (left_mem_segment ℝ (0 : EuclideanSpace ℝ (Fin d)) t)
        (right_mem_segment ℝ (0 : EuclideanSpace ℝ (Fin d)) t)
  have hpow : ‖t‖ ^ (1 + (β : ℝ)) = ‖t‖ ^ (β : ℝ) * ‖t‖ := by
    rw [show (1 : ℝ) + (β : ℝ) = (β : ℝ) + 1 by ring,
      Real.rpow_add_of_nonneg (norm_nonneg t) β.coe_nonneg zero_le_one, Real.rpow_one]
  calc
    |g t - g 0 - (fderiv ℝ g 0) t| =
        ‖g t - g 0 - (fderiv ℝ g 0) (t - 0)‖ := by simp [Real.norm_eq_abs]
    _ ≤ K * ‖t‖ ^ (β : ℝ) * ‖t - 0‖ := hTaylor
    _ = K * ‖t‖ ^ (1 + (β : ℝ)) := by rw [sub_zero, hpow]; ring

end PaperFormalization.Internal

end
