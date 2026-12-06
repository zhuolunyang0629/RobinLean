module

public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Internal.Section4FlatteningCore
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import PaperFormalization.Internal.Section3AffineGeometry
import PaperFormalization.Internal.GapDomainData
import PaperFormalization.Internal.NormCharacterization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Section 3 local chart: graph estimates and scalar algebra -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

open PaperFormalization.Section3

section Graph

variable {d : ℕ}

theorem section3LocalChart_deriv_lip {R c₁ c₂ : ℝ} {h : Fin 2 → Section4FlatteningE d → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (hc₂ : 0 < c₂) (i : Fin 2)
    {x y : Section4FlatteningE d} (hx : x ∈ Metric.ball 0 R) (hy : y ∈ Metric.ball 0 R) :
    ‖fderiv ℝ (h i) x - fderiv ℝ (h i) y‖ ≤ c₂ * ‖x - y‖ := by
  have hsemi : section3HolderSeminorm 1 (Metric.ball 0 R) (fderiv ℝ (h i)) ≤
      ENNReal.ofReal c₂ := by
    refine le_trans ?_ hg.2.2
    refine le_trans le_add_self (Finset.single_le_sum (f := fun j : Fin 2 =>
      section3SupNorm (Metric.ball 0 R) (h j) +
        section3SupNorm (Metric.ball 0 R) (fderiv ℝ (h j)) +
        section3HolderSeminorm 1 (Metric.ball 0 R) (fderiv ℝ (h j)))
      (fun j _ => bot_le) (Finset.mem_univ i))
  have hH := (section3HolderSeminorm_le_iff_holderWith 1
    (Metric.ball (0 : Section4FlatteningE d) R) (fderiv ℝ (h i)) c₂ hc₂.le).mp hsemi
  have hL := holderWith_one.mp hH
  have hd := hL.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  simp only [Subtype.dist_eq, dist_eq_norm] at hd
  exact hd

theorem section3LocalChart_value_lip {R c₁ c₂ : ℝ} {h : Fin 2 → Section4FlatteningE d → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (hc₂ : 0 < c₂) (i : Fin 2)
    {x y : Section4FlatteningE d} (hx : x ∈ Metric.ball 0 R) (hy : y ∈ Metric.ball 0 R) :
    |h i x - h i y| ≤ c₂ * ‖x - y‖ := by
  have hl := (section3_graph_lipschitz hg i).dist_le_mul x hx y hy
  rw [Real.dist_eq, dist_eq_norm] at hl
  calc |h i x - h i y| ≤ _ := hl
    _ = c₂ * ‖x - y‖ := by
      congr 1
      exact max_eq_left hc₂.le

theorem section3LocalChart_value_lip_patch {R c₁ c₂ r : ℝ}
    {h : Fin 2 → Section4FlatteningE d → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    (hc₂ : 0 < c₂) {ξ : Section4FlatteningE d}
    (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    (hsix : ∀ t ∈ Metric.ball ξ (2 * r), ‖t‖ ≤ 6 * r) (i : Fin 2)
    {t t' : Section4FlatteningE d} (ht : t ∈ Metric.ball ξ (2 * r))
    (ht' : t' ∈ Metric.ball ξ (2 * r)) :
    |h i t - h i t'| ≤ 6 * c₂ * r * ‖t - t'‖ := by
  have hb : ∀ x ∈ Metric.ball ξ (2 * r), ‖fderiv ℝ (h i) x‖ ≤ 6 * c₂ * r := fun x hx =>
    (section3_graph_deriv_at_le hg hc₂ i (hball hx)).trans
      ((mul_le_mul_of_nonneg_left (hsix x hx) hc₂.le).trans_eq (by ring))
  have hdiff : ∀ x ∈ Metric.ball ξ (2 * r), DifferentiableAt ℝ (h i) x := fun x hx =>
    ((hg.1 i).2.2.differentiableOn_one).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hball hx))
  have := (convex_ball ξ (2 * r)).norm_image_sub_le_of_norm_fderiv_le hdiff hb ht' ht
  simpa [Real.norm_eq_abs] using this

theorem section3LocalChart_ell_algebra {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {A0z A0w A1z A1w : E} {lz lw B C D : ℝ} (hlz0 : 0 ≤ lz) (hlz1 : lz ≤ 1)
    (h0 : ‖A0z - A0w‖ ≤ B) (h1 : ‖A1z - A1w‖ ≤ B) (hl : |lz - lw| ≤ C)
    (hX : ‖A0w - A1w‖ ≤ D) :
    ‖(A1z + lz • (A0z - A1z)) - (A1w + lw • (A0w - A1w))‖ ≤ 3 * B + C * D := by
  have key : (A1z + lz • (A0z - A1z)) - (A1w + lw • (A0w - A1w)) =
      (A1z - A1w) + (lz • ((A0z - A0w) - (A1z - A1w)) + (lz - lw) • (A0w - A1w)) := by
    simp only [smul_sub, sub_smul]
    abel
  rw [key]
  have hC : 0 ≤ C := (abs_nonneg _).trans hl
  have t2 : ‖lz • ((A0z - A0w) - (A1z - A1w))‖ ≤ 2 * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlz0]
    have hs := norm_sub_le (A0z - A0w) (A1z - A1w)
    have hn := norm_nonneg ((A0z - A0w) - (A1z - A1w))
    nlinarith
  have t3 : ‖(lz - lw) • (A0w - A1w)‖ ≤ C * D := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hl hX (norm_nonneg _) hC
  have s1 := norm_add_le (A1z - A1w)
    (lz • ((A0z - A0w) - (A1z - A1w)) + (lz - lw) • (A0w - A1w))
  have s2 := norm_add_le (lz • ((A0z - A0w) - (A1z - A1w))) ((lz - lw) • (A0w - A1w))
  linarith

theorem section3LocalChart_ratio_sub_le {A B δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (hB0 : 0 ≤ B / δ') (hB1 : B / δ' ≤ 1) :
    |A / δ - B / δ'| ≤ (|A - B| + |δ' - δ|) / δ := by
  have e : A / δ - B / δ' = ((A - B) + (B / δ') * (δ' - δ)) / δ := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hδ]
  apply div_le_div_of_nonneg_right _ hδ.le
  have h1 : |B / δ' * (δ' - δ)| ≤ |δ' - δ| := by
    rw [abs_mul, abs_of_nonneg hB0]
    nlinarith [abs_nonneg (δ' - δ)]
  have h2 := abs_add_le (A - B) (B / δ' * (δ' - δ))
  linarith

end Graph

end PaperFormalization.Internal
