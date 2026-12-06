module

public import PaperFormalization.Frozen.Section3GraphGeometry
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
public section
open scoped NNReal ENNReal BigOperators

namespace PaperFormalization.Internal

private noncomputable def section3_c11_term {d : ℕ} (R : ℝ)
    (h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin 2) : ℝ≥0∞ :=
  PaperFormalization.Section3.section3SupNorm (Metric.ball 0 R) (h i) +
    PaperFormalization.Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ (h i)) +
    PaperFormalization.Section3.section3HolderSeminorm 1 (Metric.ball 0 R)
      (fderiv ℝ (h i))

private theorem section3_c11_term_le {d : ℕ} {R c₁ c₂ : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ} (hg :
      PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ h) (i : Fin 2) :
    section3_c11_term R h i ≤ ENNReal.ofReal c₂ := by
  have hsingle : section3_c11_term R h i ≤ ∑ j : Fin 2, section3_c11_term R h j :=
    Finset.single_le_sum (fun j hj => bot_le) (Finset.mem_univ i)
  exact hsingle.trans hg.2.2

private theorem section3_graph_deriv_sup_le {d : ℕ} {R c₁ c₂ : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ h)
    (i : Fin 2) :
    PaperFormalization.Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ (h i)) ≤
      ENNReal.ofReal c₂ := by
  calc
    PaperFormalization.Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ (h i)) ≤
        section3_c11_term R h i := by
      dsimp [section3_c11_term]
      calc
        _ ≤ PaperFormalization.Section3.section3SupNorm (Metric.ball 0 R) (h i) +
            PaperFormalization.Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ (h i)) :=
          le_add_of_nonneg_left (by positivity)
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    _ ≤ ENNReal.ofReal c₂ := section3_c11_term_le hg i

private theorem section3_graph_deriv_holder_le {d : ℕ} {R c₁ c₂ : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ h)
    (i : Fin 2) :
    PaperFormalization.Section3.section3HolderSeminorm 1 (Metric.ball 0 R)
      (fderiv ℝ (h i)) ≤ ENNReal.ofReal c₂ := by
  calc
    PaperFormalization.Section3.section3HolderSeminorm 1 (Metric.ball 0 R)
        (fderiv ℝ (h i)) ≤ section3_c11_term R h i := by
      dsimp [section3_c11_term]
      calc
        _ ≤ PaperFormalization.Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ (h i)) +
            PaperFormalization.Section3.section3HolderSeminorm 1 (Metric.ball 0 R)
              (fderiv ℝ (h i)) := le_add_of_nonneg_left (by positivity)
        _ ≤ _ := by
          have hsup : 0 ≤ PaperFormalization.Section3.section3SupNorm
              (Metric.ball 0 R) (h i) := bot_le
          calc
            _ ≤ PaperFormalization.Section3.section3SupNorm (Metric.ball 0 R) (h i) +
                (PaperFormalization.Section3.section3SupNorm (Metric.ball 0 R)
                  (fderiv ℝ (h i)) +
                  PaperFormalization.Section3.section3HolderSeminorm 1 (Metric.ball 0 R)
                    (fderiv ℝ (h i))) := le_add_of_nonneg_left hsup
            _ = _ := by rw [add_assoc]
    _ ≤ ENNReal.ofReal c₂ := section3_c11_term_le hg i

theorem section3_graph_deriv_norm_le {d : ℕ} {R c₁ c₂ : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ h)
    (hc₂ : 0 < c₂) (i : Fin 2) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.ball 0 R) :
    ‖fderiv ℝ (h i) x‖ ≤ c₂ := by
  have hpoint : ENNReal.ofReal ‖fderiv ℝ (h i) x‖ ≤
      PaperFormalization.Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ (h i)) := by
    simpa [PaperFormalization.Section3.section3SupNorm] using
      (le_iSup (fun y : {y : EuclideanSpace ℝ (Fin d) // y ∈ Metric.ball 0 R} =>
        ENNReal.ofReal ‖fderiv ℝ (h i) y‖) ⟨x, hx⟩)
  have hbound := hpoint.trans (section3_graph_deriv_sup_le hg i)
  exact (ENNReal.ofReal_le_ofReal_iff hc₂.le).mp hbound

private theorem section3_graph_deriv_lipschitz {d : ℕ} {R c₁ c₂ : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ h)
    (hc₂ : 0 < c₂) (i : Fin 2) :
    LipschitzWith (⟨c₂, hc₂.le⟩ : ℝ≥0)
      (fun x : {x : EuclideanSpace ℝ (Fin d) // x ∈ Metric.ball 0 R} =>
        fderiv ℝ (h i) x) := by
  let f : {x : EuclideanSpace ℝ (Fin d) // x ∈ Metric.ball 0 R} →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun x => fderiv ℝ (h i) x
  have hnorm : eHolderNorm 1 f ≤ ENNReal.ofReal c₂ := by
    simpa [f, PaperFormalization.Section3.section3HolderSeminorm] using
      section3_graph_deriv_holder_le hg i
  have hfinite : eHolderNorm 1 f < ∞ := by
    exact lt_of_le_of_lt hnorm ENNReal.ofReal_lt_top
  have hmem : MemHolder 1 f := eHolderNorm_lt_top.mp hfinite
  let K : ℝ≥0 := ⟨c₂, hc₂.le⟩
  have hcoe : (nnHolderNorm 1 f : ℝ≥0∞) ≤ (K : ℝ≥0∞) := by
    calc
      (nnHolderNorm 1 f : ℝ≥0∞) ≤ eHolderNorm 1 f := coe_nnHolderNorm_le_eHolderNorm
      _ ≤ ENNReal.ofReal c₂ := hnorm
      _ = (K : ℝ≥0∞) := by
        rw [ENNReal.ofReal_eq_coe_nnreal hc₂.le]
        exact congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (Subtype.ext rfl)
  have hconst : nnHolderNorm 1 f ≤ K := ENNReal.coe_le_coe.mp hcoe
  simpa [K] using holderWith_one.mp (hmem.holderWith.mono hconst)

theorem section3_graph_deriv_at_le {d : ℕ} {R c₁ c₂ : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ h)
    (hc₂ : 0 < c₂) (i : Fin 2) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.ball 0 R) :
    ‖fderiv ℝ (h i) x‖ ≤ c₂ * ‖x‖ := by
  have hD0 : fderiv ℝ (h i) 0 = 0 := (hg.1 i).2.1.fderiv
  have hR : 0 < R := by
    have hx' : dist x (0 : EuclideanSpace ℝ (Fin d)) < R := Metric.mem_ball.mp hx
    have hxnorm : ‖x‖ < R := by simpa [dist_eq_norm] using hx'
    exact lt_of_le_of_lt (norm_nonneg x) hxnorm
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 R := by
    simpa [Metric.mem_ball] using hR
  let K : ℝ≥0 := ⟨c₂, hc₂.le⟩
  have hdist := (section3_graph_deriv_lipschitz hg hc₂ i).dist_le_mul
    (⟨x, hx⟩ : {x : EuclideanSpace ℝ (Fin d) // x ∈ Metric.ball 0 R})
    ⟨0, h0⟩
  have hdist' : ‖fderiv ℝ (h i) x - fderiv ℝ (h i) 0‖ ≤
      (K : ℝ) * ‖x - 0‖ := by
    simpa only [dist_eq_norm, Subtype.dist_eq] using hdist
  have hK : (K : ℝ) = c₂ := rfl
  calc
    ‖fderiv ℝ (h i) x‖ = ‖fderiv ℝ (h i) x - fderiv ℝ (h i) 0‖ := by
      rw [hD0, sub_zero]
    _ ≤ (K : ℝ) * ‖x - 0‖ := hdist'
    _ = c₂ * ‖x‖ := by rw [hK, sub_zero]

theorem section3_graph_value_quadratic_bound {d : ℕ} {R c₁ c₂ : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ h)
    (hc₂ : 0 < c₂) {i : Fin 2} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ Metric.ball 0 R) :
    |h i ξ| ≤ c₂ * ‖ξ‖ ^ 2 := by
  let s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖ξ‖
  have hξs : ξ ∈ s := by simp [s]
  have h0s : (0 : EuclideanSpace ℝ (Fin d)) ∈ s := by simp [s]
  have hξnorm : ‖ξ‖ < R := by simpa [Metric.mem_ball] using hξ
  have hbound : ∀ x ∈ s, ‖fderiv ℝ (h i) x‖ ≤ c₂ * ‖ξ‖ := by
    intro x hx
    have hxnorm : ‖x‖ ≤ ‖ξ‖ := by
      simpa [s, Metric.mem_closedBall, dist_eq_norm] using hx
    have hxball : x ∈ Metric.ball 0 R := by
      apply Metric.mem_ball.mpr
      simpa [dist_eq_norm] using lt_of_le_of_lt hxnorm hξnorm
    exact (section3_graph_deriv_at_le hg hc₂ i hxball).trans
      (mul_le_mul_of_nonneg_left hxnorm hc₂.le)
  have hdiff : ‖h i ξ - h i 0‖ ≤ (c₂ * ‖ξ‖) * ‖ξ - 0‖ :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖ξ‖).norm_image_sub_le_of_norm_fderiv_le
      (f := h i) (x := 0) (y := ξ)
      (fun x hx => ((hg.1 i).2.2.differentiableOn_one).differentiableAt
        (Metric.isOpen_ball.mem_nhds (by
          have hxnorm : ‖x‖ ≤ ‖ξ‖ := by
            simpa [s, Metric.mem_closedBall, dist_eq_norm] using hx
          have hξnorm' : ‖ξ‖ < R := by simpa [Metric.mem_ball] using hξ
          apply Metric.mem_ball.mpr
          simpa [dist_eq_norm] using lt_of_le_of_lt hxnorm hξnorm')))
      hbound h0s hξs
  have hzero : h i 0 = 0 := (hg.1 i).1
  simpa [hzero, Real.norm_eq_abs, pow_two, mul_assoc] using hdiff

theorem section3_reciprocal_sqrt_error (x : ℝ) (_hx : 0 ≤ x) :
    0 ≤ 1 - 1 / Real.sqrt (1 + x ^ 2) ∧
      1 - 1 / Real.sqrt (1 + x ^ 2) ≤ x ^ 2 := by
  have hspos : 0 < Real.sqrt (1 + x ^ 2) := by positivity
  have hsone : 1 ≤ Real.sqrt (1 + x ^ 2) := by
    rw [Real.one_le_sqrt]
    nlinarith [sq_nonneg x]
  have hssmall : Real.sqrt (1 + x ^ 2) ≤ 1 + x ^ 2 / 2 := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have hrecip_le_one : 1 / Real.sqrt (1 + x ^ 2) ≤ 1 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hsone
    simpa using this
  have hrecip_lower : 1 / (1 + x ^ 2 / 2) ≤ 1 / Real.sqrt (1 + x ^ 2) :=
    one_div_le_one_div_of_le hspos hssmall
  constructor
  · linarith
  · have hsmall : 1 - 1 / Real.sqrt (1 + x ^ 2) ≤ 1 - 1 / (1 + x ^ 2 / 2) := by
      linarith
    have hcalc : 1 - 1 / (1 + x ^ 2 / 2) ≤ x ^ 2 := by
      have hden : 0 < 1 + x ^ 2 / 2 := by positivity
      field_simp [ne_of_gt hden]
      nlinarith [sq_nonneg x]
    exact hsmall.trans hcalc

end PaperFormalization.Internal
