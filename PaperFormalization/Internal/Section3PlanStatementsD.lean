module

public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3DatumPatch
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Frozen.Section3HolderNorm
public import PaperFormalization.Frozen.Section3AverageL2
public import PaperFormalization.Frozen.Section3GraphGeometry
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Section 3 statements: norm utilities, patch geometry and normalized affine data

Proof-free proposition definitions. The theorems proving them live in
`Section3NormUtil*`, `Section3PatchGeometry*` and `Section3AffineData*`. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- Changing the subtracted constant in the frozen averaged L² norm costs `|c - c'|`. -/
@[expose] def section3_averageL2_shift_statement : Prop :=
  ∀ (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c c' : ℝ),
    MeasurableSet S → 0 < volume S → volume S < (∞ : ℝ≥0∞) → MemLp f 2 (volume.restrict S) →
    section3AverageL2 S (fun x => f x - c') ≤
      section3AverageL2 S (fun x => f x - c) + ENNReal.ofReal |c - c'|

/-- A uniform local β-Hölder bound at scale δ plus a sup bound gives the frozen all-pairs
seminorm (used to patch Dong balls into the r-patch). -/
@[expose] def section3_holder_patch_statement : Prop :=
  ∀ (d : ℕ) (F : Type) [NormedAddCommGroup F] (β : ℝ≥0), 0 < β → β ≤ 1 →
  ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → F)
    (δ M K : ℝ), 0 < δ → 0 ≤ M → 0 ≤ K →
    (∀ x ∈ S, ‖f x‖ ≤ K) →
    (∀ x ∈ S, ∀ y ∈ S, dist x y < δ → ‖f x - f y‖ ≤ M * dist x y ^ (β : ℝ)) →
    section3HolderSeminorm β S f ≤ ENNReal.ofReal (M + 2 * K * δ ^ (-(β : ℝ)))

/-- Legal patch geometry. For a legal centre, the scale, the 2r tangential patch, the datum patch and the
gap thickness on the 2r patch are controlled by constants chosen before ε, ξ, h. -/
@[expose] def section3_patch_geometry_statement : Prop :=
  ∀ (d : ℕ) (R c₁ c₂ : ℝ), 0 < R → 0 < c₁ → 0 < c₂ →
  ∃ κ₁ κ₂ : ℝ, 0 < κ₁ ∧ κ₁ ≤ κ₂ ∧
  ∀ (ε : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)),
    0 < ε → section3_graph_geometry R c₁ c₂ h → ξ ∈ Metric.ball 0 R →
    let r := section3Scale ε ξ
    ‖ξ‖ + 2 * r ≤ R →
    0 < r ∧ ‖ξ‖ ≤ 4 * r ∧ ε ≤ 16 * r ^ 2 ∧ r ≤ R / 2 ∧
    Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R ∧
    (0 : EuclideanSpace ℝ (Fin d)) ∈ section3DatumPatch R ξ (4 * r) ∧
    Metric.ball ξ (2 * r) ⊆ section3DatumPatch R ξ (4 * r) ∧
    ∀ t ∈ Metric.ball ξ (2 * r),
      ‖t‖ ≤ 6 * r ∧
      κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2

/-- Normalized affine data. With `m = (g₀(ξ)+g₁(ξ))/2` and the unique affine correction `B₀ + A₀ x_n`, the new
data vanish at ξ, their rescaled sup + β-seminorm on `B'(0,2)` are `≤ C (r^β G + J)`, the
correction is `O(r²|Δg(ξ)|)` on the 2r patch, and the centre/origin comparisons hold;
C depends only on (β, γ₀, R, c₁, c₂). -/
@[expose] def section3_affine_data_statement : Prop :=
  ∀ (d : ℕ) (β : ℝ≥0), 0 < β → β < 1 →
  ∀ (γ₀ R c₁ c₂ : ℝ), 0 < γ₀ → 0 < R → 0 < c₁ → 0 < c₂ →
  ∃ C : ℝ, 0 < C ∧
  ∀ (ε γ : ℝ) (h g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)),
    0 < ε → γ₀ ≤ γ → section3_graph_geometry R c₁ c₂ h → ξ ∈ Metric.ball 0 R →
    (∀ i, section3HolderNorm β (Metric.ball 0 R) (g i) < (∞ : ℝ≥0∞)) →
    let r := section3Scale ε ξ
    ‖ξ‖ + 2 * r ≤ R →
    let S := section3DatumPatch R ξ (4 * r)
    let G := section3HolderSeminorm β S (g 0) + section3HolderSeminorm β S (g 1)
    let J := ENNReal.ofReal (r * |g 0 0 - g 1 0|)
    let m := (g 0 ξ + g 1 ξ) / 2
    let p := ε / 2 + h 0 ξ + γ / Real.sqrt (1 + ‖fderiv ℝ (h 0) ξ‖ ^ 2)
    let q := -ε / 2 + h 1 ξ - γ / Real.sqrt (1 + ‖fderiv ℝ (h 1) ξ‖ ^ 2)
    let A₀ := (g 0 ξ - g 1 ξ) / (p - q)
    let B₀ := m + (p * (g 1 ξ - m) - q * (g 0 ξ - m)) / (p - q)
    let gt : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := fun i t =>
      g i t - B₀ - A₀ * ((if i = 0 then ε / 2 else -ε / 2) + h i t) -
        γ * ((if i = 0 then A₀ else -A₀) / Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))
    0 < p - q ∧
    (∀ i, gt i ξ = 0) ∧
    γ * |A₀| ≤ C * |g 0 ξ - g 1 ξ| ∧
    (∀ t ∈ Metric.ball ξ (2 * r), ∀ s : ℝ, |s| ≤ ε / 2 + |h 0 t| + |h 1 t| →
      |B₀ - m + A₀ * s| ≤ C * r ^ 2 * |g 0 ξ - g 1 ξ|) ∧
    (∀ i, section3SupNorm (Metric.ball 0 2) (fun z => gt i (ξ + r • z)) +
        section3HolderSeminorm β (Metric.ball 0 2) (fun z => gt i (ξ + r • z)) ≤
      ENNReal.ofReal C * (ENNReal.ofReal (r ^ (β : ℝ)) * G + J)) ∧
    ENNReal.ofReal (r * |g 0 ξ - g 1 ξ|) ≤
      ENNReal.ofReal C * (J + ENNReal.ofReal (r ^ (β : ℝ)) * G) ∧
    ENNReal.ofReal |m - (g 0 0 + g 1 0) / 2| ≤
      ENNReal.ofReal C * (ENNReal.ofReal (r ^ (β : ℝ)) * G)

end PaperFormalization.Internal
