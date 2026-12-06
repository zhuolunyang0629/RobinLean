module

public import PaperFormalization.Internal.Section5GraphRebudget
public import PaperFormalization.Internal.Section3AffineGeometry

/-! # Section 8 bonding: face-graph bounds from the `C²,σ` norms (independent of `c₂`) -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal ContDiff
open PaperFormalization PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

theorem section8_bond_graph_bounds {d : ℕ} (σ : ℝ≥0) (R c₁ c₂ : ℝ) (M : Fin 2 → ℝ)
    (h : Fin 2 → section4C2Graph d R) (hR : 0 < R) (hM : ∀ i, 0 ≤ M i)
    (hgraphs : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (hnorms : ∀ i, section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) (i : Fin 2) :
    ContDiffOn ℝ 1 (h i).val (Metric.ball 0 R) ∧ (h i).val 0 = 0 ∧
    (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖fderiv ℝ (h i).val t‖ ≤ 1 + M 0 + M 1) ∧
    (∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ t' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖fderiv ℝ (h i).val t - fderiv ℝ (h i).val t'‖ ≤ (1 + M 0 + M 1) * ‖t - t'‖) := by
  have hgeo := section5_graph_norm_rebudget d R c₁ c₂ σ M h hR hM hgraphs hnorms
  have hL : 0 < 1 + M 0 + M 1 := by linarith [hM 0, hM 1]
  have hMi : M i ≤ 1 + M 0 + M 1 := by
    fin_cases i <;> simp <;> linarith [hM 0, hM 1]
  refine ⟨(h i).property.of_le (by norm_num), (hgraphs.1 i).1,
    fun t ht => section3_graph_deriv_norm_le hgeo hL i ht, ?_⟩
  intro t ht t' ht'
  have hsum := section5_c11_sum_le_c2_norm σ (h i) (M i) (hnorms i)
  have hH : section3HolderSeminorm 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
      (fderiv ℝ (h i).val) ≤ ENNReal.ofReal (M i) :=
    le_trans (le_add_self) hsum
  have hw := (section3HolderSeminorm_le_iff_holderWith 1 _ _ (M i) (hM i)).mp hH
  have hd := hw.dist_le (x := ⟨t, ht⟩) (y := ⟨t', ht'⟩)
  rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm] at hd
  simp only [NNReal.coe_one, Real.rpow_one] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right hMi (norm_nonneg _))

end PaperFormalization.Internal

end
