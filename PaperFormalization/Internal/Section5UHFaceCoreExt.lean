module

public import PaperFormalization.Internal.Section5UHFaceCorePair
public import PaperFormalization.Internal.Section5UHFaceExtensionNorm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Lemma 5.5, face step: the one-sided extension across `∂D`

Combines the pair bound and the Cauchy property with `section5_uh_face_extension`. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal

namespace PaperFormalization.Internal

open PaperFormalization.Section3

variable {n : ℕ}

theorem section5_uh_face_core {D D' Ω U W G : Set (EuclideanSpace ℝ (Fin n))}
    {ρc ε δ ρ L K₀ K₁ K₂ : ℝ} {β : ℝ≥0} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hD : IsOpen D) (hΩ : IsOpen Ω) (hDΩ : D ⊆ Ω) (hρc : 1 < ρc)
    (hcl : ∀ x ∈ D, ∀ y ∈ frontier Ω, ρc ≤ dist x y) (hε : 0 < ε)
    (hgap : ∀ x ∈ D, ∀ y ∈ D', ε ≤ dist x y) (hδ : 0 < δ) (hU : IsOpen U)
    (hUdef : ∀ p ∈ Ω, p ∉ closure D → p ∉ closure D' → p ∈ U) (hUD : ∀ p ∈ U, p ∉ closure D)
    (hW : ∀ p ∈ U, (∃ d ∈ D, dist p d < δ) → p ∈ W) (hWU : W ⊆ U)
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hcharts : ∀ b ∈ frontier D, ∃ (c : EuclideanSpace ℝ (Fin n))
      (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
      (q : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (rh rv : ℝ), section5_uh_face_chart D L ρ b c R q rh rv)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hv : ∀ x ∈ U, DifferentiableAt ℝ v x) (hvb : ∀ x ∈ U, |v x| ≤ K₀)
    (hgrad : ∀ x ∈ W, x ∉ G → ‖fderiv ℝ v x‖ ≤ K₁)
    (hhol : ∀ x ∈ W, x ∈ G → ∀ y ∈ W, y ∈ G → |v x - v y| ≤ K₂ * ‖x - y‖ ^ (β : ℝ))
    (hGc : IsClosed G) :
    ContinuousOn (section5_uh_face_ext U v) (U ∪ frontier D) ∧
    section3HolderNorm β (frontier D) (section5_uh_face_ext U v) ≤
      ENNReal.ofReal (K₀ + max (2 * K₁ * (1 + L) * ρ ^ (1 - (β : ℝ)) + K₂ * (1 + L) ^ (β : ℝ))
        (2 * K₀ / ρ ^ (β : ℝ))) := by
  have hvW : ∀ x ∈ W, DifferentiableAt ℝ v x := fun x hx => hv x (hWU hx)
  have hca := section5_uh_face_cauchy hD hΩ hDΩ hρc hcl hε hgap hδ hUdef hUD hW hρ hL hcharts hβ hK₁ hK₂
    hvW hgrad hhol hGc
  have hpa := section5_uh_face_pair hD hΩ hDΩ hρc hcl hε hgap hδ hUdef hW hρ hL hcharts hβ1 hK₁ hK₂
    hvW hgrad hhol hGc
  have hA : 0 ≤ 2 * K₁ * (1 + L) * ρ ^ (1 - (β : ℝ)) + K₂ * (1 + L) ^ (β : ℝ) := by
    have := Real.rpow_nonneg hρ.le (1 - (β : ℝ))
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + L) (β : ℝ)
    positivity
  exact section5_uh_face_extension hβ hK₀ hA hρ hU
    (fun x hx hxU => hUD x hxU (frontier_subset_closure hx))
    (fun x hx => (hv x hx).continuousAt.continuousWithinAt) hvb
    (fun x hx => (hca x hx).1) (fun x hx => (hca x hx).2) hpa

end PaperFormalization.Internal
