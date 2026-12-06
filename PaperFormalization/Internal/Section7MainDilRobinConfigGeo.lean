module

public import PaperFormalization.Internal.Section7MainDilRobinMeasure
public import PaperFormalization.Internal.Section7MainStatementsHelpers
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # DIL-A2, configuration geometry under the dilation `x ↦ μ x`

Images of the balls of the `μ`-configuration of Theorem 1.2 (`B_{5/μ}`, `B_{1/μ}(±(1/μ + ε/2) eₙ)`) are the
unit-configuration balls `t7Ω`, `t7D (μ ε)`; the inclusion, clearance and gap binders scale by `μ`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology Pointwise

namespace PaperFormalization.Internal

/-- Image of a ball under the dilation by `μ > 0`. -/
theorem section7_dilrobin_image_ball {d : ℕ} (μ : ℝ) (hμ : 0 < μ)
    (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (fun x => μ • x) '' Metric.ball c r = Metric.ball (μ • c) (μ * r) := by
  rw [Set.image_smul, smul_ball hμ.ne', Real.norm_eq_abs, abs_of_pos hμ]

/-- The outer ball `B_{5/μ}` dilates to `B₅`. -/
theorem section7_dilrobin_image_outer (n : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    (t7Ω n : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => μ • x) '' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (5 / μ) := by
  rw [section7_dilrobin_image_ball μ hμ, smul_zero, mul_div_cancel₀ _ hμ.ne']
  rfl

/-- The inclusion balls of the `μ`-configuration dilate to those of the unit configuration with gap `μ ε`. -/
theorem section7_dilrobin_image_inclusion (n : ℕ) (hn : 2 ≤ n) (μ : ℝ) (hμ : 0 < μ) (ε : ℝ)
    (i : Fin 2) :
    (t7D n hn (μ * ε) i : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x => μ • x) '' Metric.ball
        ((if i = 0 then 1 / μ + ε / 2 else -(1 / μ + ε / 2)) • t7eN n hn) (1 / μ) := by
  rw [section7_dilrobin_image_ball μ hμ, smul_smul, mul_one_div_cancel hμ.ne']
  change Metric.ball _ 1 = Metric.ball _ 1
  congr 2
  split_ifs
  · rw [mul_add, mul_one_div_cancel hμ.ne']
    ring
  · rw [mul_neg, mul_add, mul_one_div_cancel hμ.ne']
    ring

/-- Distances scale by `μ > 0`. -/
theorem section7_dilrobin_dist {d : ℕ} (μ : ℝ) (hμ : 0 < μ) (x y : EuclideanSpace ℝ (Fin d)) :
    dist (μ • x) (μ • y) = μ * dist x y := by
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hμ]

/-- Inclusion binder under the dilation. -/
theorem section7_dilrobin_inside {d : ℕ} (μ : ℝ)
    (Ω Ω' : Set (EuclideanSpace ℝ (Fin d))) (D D' : Fin 2 → Set (EuclideanSpace ℝ (Fin d)))
    (hΩ' : Ω' = (fun x => μ • x) '' Ω) (hD' : ∀ i, D' i = (fun x => μ • x) '' D i)
    (hD_inside : ∀ i, D i ⊆ Ω) : ∀ i, D' i ⊆ Ω' := by
  intro i
  rw [hD' i, hΩ']
  exact Set.image_mono (hD_inside i)

/-- Clearance binder under the dilation (`ρ' = μ ρ`). -/
theorem section7_dilrobin_clearance {d : ℕ} (μ : ℝ) (hμ : 0 < μ)
    (Ω Ω' : Set (EuclideanSpace ℝ (Fin d))) (D D' : Fin 2 → Set (EuclideanSpace ℝ (Fin d)))
    (hΩ' : Ω' = (fun x => μ • x) '' Ω) (hD' : ∀ i, D' i = (fun x => μ • x) '' D i)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ D 0 ∪ D 1, ∀ y ∈ frontier Ω, ρ ≤ dist x y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ D' 0 ∪ D' 1, ∀ y ∈ frontier Ω', ρ ≤ dist x y := by
  obtain ⟨ρ, hρ, hcl⟩ := hclearance
  refine ⟨μ * ρ, mul_pos hμ hρ, ?_⟩
  intro x hx y hy
  rw [hD' 0, hD' 1, ← Set.image_union] at hx
  rw [hΩ', ← (isHomeomorph_smul₀ hμ.ne').image_frontier] at hy
  obtain ⟨x0, hx0, rfl⟩ := hx
  obtain ⟨y0, hy0, rfl⟩ := hy
  rw [section7_dilrobin_dist μ hμ]
  exact mul_le_mul_of_nonneg_left (hcl x0 hx0 y0 hy0) hμ.le

/-- Gap binder under the dilation (`ε' = μ ε`). -/
theorem section7_dilrobin_gap {d : ℕ} (μ : ℝ) (hμ : 0 < μ) (ε : ℝ)
    (D D' : Fin 2 → Set (EuclideanSpace ℝ (Fin d)))
    (hD' : ∀ i, D' i = (fun x => μ • x) '' D i)
    (hgap : ∀ x ∈ D 0, ∀ y ∈ D 1, ε ≤ dist x y) :
    ∀ x ∈ D' 0, ∀ y ∈ D' 1, μ * ε ≤ dist x y := by
  intro x hx y hy
  rw [hD' 0] at hx
  rw [hD' 1] at hy
  obtain ⟨x0, hx0, rfl⟩ := hx
  obtain ⟨y0, hy0, rfl⟩ := hy
  rw [section7_dilrobin_dist μ hμ]
  exact mul_le_mul_of_nonneg_left (hgap x0 hx0 y0 hy0) hμ.le

end PaperFormalization.Internal

end
