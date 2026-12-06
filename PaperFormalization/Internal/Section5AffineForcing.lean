module

public import PaperFormalization.Internal.Section5AffineForcingCore
public import PaperFormalization.Internal.Section5QuadraticRemainder
public import PaperFormalization.Internal.Section5AffineCoefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Affine forcing bounds (Section 5)

`section5_affine_forcing_bounds`: after subtracting the affine function with the coefficients
`section5AffineCoefficients`, the forcing `G₂` is `O(|t|^{1+β})` when `μγ ≠ 1`, and in the critical
case `μγ = 1` it is within `O(|t|²)` of `Gcrit`, which is `O((1/k₀ + 1/k₁)|t|)`. The constant
depends only on `(d, R, μ, γ, k₀, K, σ, β, M)`. -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal ContDiff Topology BigOperators
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

local notation "A26Space" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))

theorem section5_affine_forcing_bounds : ∀ (d : ℕ) (R μ γ k₀ K : ℝ)
    (hR : 0 < R) (hμ : 0 < μ) (hγ : 0 < γ)
    (σ β : ℝ≥0) (hσ : 0 < σ) (hσ1 : σ < 1),
  0 < β → β ≤ σ → 0 < k₀ → 0 ≤ K →
  ∀ M : Fin 2 → ℝ, (∀ i, 0 ≤ M i) →
  ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (hε : 0 < ε)
    (h : Fin 2 → Section4.section4C2Graph d R)
    (g : Fin 2 → A26Space d → ℝ) (hg : ∀ i, DifferentiableAt ℝ (g i) 0)
    (k : Fin 2 → ℝ), (∀ i, k₀ ≤ k i) →
  (∀ i, (h i).val 0 = 0 ∧ HasFDerivAt (h i).val (0 : A26Space d →L[ℝ] ℝ) 0) →
  (∀ i, Section4.section4C2HolderNorm σ (h i) = ENNReal.ofReal (M i)) →
  section5_quadratic_gap hR μ hμ σ hσ hσ1 h →
  (∀ i, ContDiffOn ℝ 1 (g i) (Metric.ball 0 R)) →
  (∀ i, |g i 0| ≤ K) →
  (∀ i, Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ (g i)) +
    Section3.section3HolderSeminorm β (Metric.ball 0 R) (fderiv ℝ (g i)) ≤
      ENNReal.ofReal (K / k i)) →
  let coeff := section5AffineCoefficients ε μ γ hε hμ hγ g hg
  let A := coeff.1
  let b := coeff.2.1
  let bn := coeff.2.2
  let scale : Fin 2 → A26Space d → ℝ := fun i t => Real.sqrt (1 + ‖fderiv ℝ (h i).val t‖ ^ 2)
  let gNew : Fin 2 → A26Space d → ℝ := fun i t => g i t - A - inner ℝ b t -
    bn * ((if i = 0 then ε / 2 else -ε / 2) + (h i).val t) -
    γ * ((if i = 0 then -inner ℝ b (gradient (h i).val t) + bn
      else inner ℝ b (gradient (h i).val t) - bn) / scale i t)
  let G₂ : A26Space d → ℝ := fun t => -γ⁻¹ * scale 0 t * gNew 0 t - γ⁻¹ * scale 1 t * gNew 1 t
  let Gcrit : A26Space d → ℝ := fun t => -γ⁻¹ * (g 0 t - g 0 0 + g 1 t - g 1 0)
  ∀ t ∈ Metric.ball (0 : A26Space d) R,
    (μ * γ ≠ 1 → |G₂ t| ≤ C * ‖t‖ ^ (1 + (β : ℝ))) ∧
    (μ * γ = 1 → |Gcrit t| ≤ C * (1 / k 0 + 1 / k 1) * ‖t‖ ∧
      |G₂ t - Gcrit t| ≤ C * ‖t‖ ^ 2) := by
  intro d R μ γ k₀ K hR hμ hγ σ β hσ hσ1 hβ hβσ hk₀ hK M hM
  have hM0 := hM 0
  have hM1 := hM 1
  obtain ⟨Aq, hAq, hAqp⟩ := section5_quadratic_remainder_uniform d R μ hR hμ σ hσ hσ1 M hM
  obtain ⟨BX, hBXd⟩ : ∃ x : ℝ, x = K / k₀ * (1 + R ^ (β : ℝ)) * R + K +
      K / (k₀ * |μ * γ - 1|) * R + K / γ * (M 0 + M 1) * R ^ 2 := ⟨_, rfl⟩
  have hBX0 : 0 ≤ BX := by rw [hBXd]; positivity
  obtain ⟨C1, hC1d⟩ : ∃ x : ℝ, x = γ⁻¹ * (2 * (K / k₀) + K / γ * (M 0 + M 1) *
      R ^ (1 - (β : ℝ)) + γ * (K / (k₀ * |μ * γ - 1|)) * Aq * R ^ ((σ : ℝ) - β) +
      (M 0 ^ 2 + M 1 ^ 2) / 2 * BX * R ^ (1 - (β : ℝ))) := ⟨_, rfl⟩
  obtain ⟨C2, hC2d⟩ : ∃ x : ℝ, x = γ⁻¹ * K * (1 + R ^ (β : ℝ)) := ⟨_, rfl⟩
  obtain ⟨C3, hC3d⟩ : ∃ x : ℝ, x = γ⁻¹ * (K / γ * (M 0 + M 1) +
      (M 0 ^ 2 + M 1 ^ 2) / 2 * BX) := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by rw [hC1d]; positivity
  have hC20 : 0 ≤ C2 := by rw [hC2d]; positivity
  have hC30 : 0 ≤ C3 := by rw [hC3d]; positivity
  refine ⟨1 + C1 + C2 + C3, by linarith, ?_⟩
  intro ε hε h g hg k hk hh hhn hgap hgc hg0 hgn
  have hd0 : ∀ i, ‖fderiv ℝ (g i) 0‖ ≤ K / k₀ := fun i =>
    (section5_af_g_jet β (g i) hR hK (lt_of_lt_of_le hk₀ (hk i)) (hgc i) (hgn i)).1.trans
      (div_le_div_of_nonneg_left hK hk₀ (hk i))
  obtain ⟨hb, hbn⟩ := section5_af_coeff_bounds d ε μ γ K k₀ hε hμ hγ hK hk₀ g hg hg0 hd0
  obtain ⟨n1, n2, n3, n4⟩ := section5_affine_coefficient_cancellation d ε μ γ hε hμ hγ g hg
  intro coeff A b bn scale gNew G₂ Gcrit
  exact section5_af_core d R μ γ k₀ K ε Aq BX (1 + C1 + C2 + C3) A bn σ β hR hγ hβσ hσ1 hk₀ hK
    hAq.le M hM h g k b hk hh hhn (fun t ht => (hAqp h hhn hgap t ht).2) hgc hgn n1 n2 n3 n4 hb hbn
    (by rw [hBXd]) (by rw [← hC1d]; linarith) (by rw [← hC2d]; linarith)
    (by rw [← hC3d]; linarith)

end PaperFormalization.Internal

end
