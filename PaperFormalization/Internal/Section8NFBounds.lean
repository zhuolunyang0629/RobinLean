module

public import PaperFormalization.Internal.Section8NFCoeff
public import PaperFormalization.Internal.Section3NeumannFormScalar
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Section 8, NF-V T1: pointwise and Lipschitz/Hölder bounds of the variable coefficients

Copies of the bounds of `Section3NeumannFormBounds` for the coefficients of `Section8NFCoeff`: the scalar
lemmas of `Section3NeumannFormScalar` are applied with the area bound `σ = (1 + c₂)/γ₀` and the area
Lipschitz constant `L = c₂/γ₀ + (1 + c₂)Λ/γ₀²` (`s8NFArea_bounds`, `s8NFArea_sub_le`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3
open PaperFormalization.Internal.A52

section S8NFBounds

variable {n : ℕ}

theorem s8NF_vert_norm
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) (x : ℝ) :
    ‖x • section3NFVert Q‖ = |x| := by
  rw [norm_smul, section3NFVert_norm, mul_one, Real.norm_eq_abs]

theorem s8NF_vert_sub_norm
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) (x y : ℝ) :
    ‖x • section3NFVert Q - y • section3NFVert Q‖ = |x - y| := by
  rw [← sub_smul, s8NF_vert_norm]

theorem s8NFDrift_norm_le {R c₁ c₂ γ₀ Λ r : ℝ} (hr : 0 < r) (hc₂ : 0 < c₂) (hγ₀ : 0 < γ₀)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    {Γ : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hΓ : s8FaceBonding R γ₀ Λ Γ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2) :
    ‖s8NFDrift Γ h Q ξ r z‖ ≤ r * ((1 + c₂) / γ₀) := by
  rw [s8NFDrift, s8NF_vert_norm]
  exact section3NF_q_abs_le hr (section3LocalChartLam_mem hr Q hz)
    (s8NFArea_bounds hr hc₂ hγ₀ hg hΓ Q hball hz 0) (s8NFArea_bounds hr hc₂ hγ₀ hg hΓ Q hball hz 1)

theorem s8NFDrift_sub_le {R c₁ c₂ γ₀ Λ r : ℝ} (hr : 0 < r) (hc₂ : 0 < c₂) (hγ₀ : 0 < γ₀)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    {Γ : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hΓ : s8FaceBonding R γ₀ Λ Γ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z y : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2)
    (hy : y ∈ section3LocalChartSlab Q r 2) :
    ‖s8NFDrift Γ h Q ξ r z - s8NFDrift Γ h Q ξ r y‖ ≤
      ((1 + c₂) / γ₀ + (c₂ / γ₀ + (1 + c₂) * Λ / γ₀ ^ 2) * r ^ 2) * ‖z - y‖ := by
  rw [s8NFDrift, s8NFDrift, s8NF_vert_sub_norm]
  exact section3NF_q_sub_le hr (norm_nonneg (z - y)) (section3LocalChartLam_mem hr Q hy)
    (section3LocalChartLam_sub_abs_le hr Q z y)
    (s8NFArea_bounds hr hc₂ hγ₀ hg hΓ Q hball hz 0) (s8NFArea_bounds hr hc₂ hγ₀ hg hΓ Q hball hz 1)
    (s8NFArea_sub_le hr hc₂ hγ₀ hg hΓ Q hball hz hy 0)
    (s8NFArea_sub_le hr hc₂ hγ₀ hg hΓ Q hball hz hy 1)

theorem s8NFZeroth_abs_le {R c₁ c₂ γ₀ Λ r : ℝ} (hr : 0 < r) (hc₂ : 0 < c₂) (hγ₀ : 0 < γ₀)
    {h : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    {Γ : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hΓ : s8FaceBonding R γ₀ Λ Γ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2) :
    |s8NFZeroth Γ h Q ξ r z| ≤ (1 + c₂) / γ₀ := by
  have h0 := s8NFArea_bounds hr hc₂ hγ₀ hg hΓ Q hball hz 0
  have h1 := s8NFArea_bounds hr hc₂ hγ₀ hg hΓ Q hball hz 1
  have hnn : 0 ≤ (s8NFArea Γ h Q ξ r 0 z + s8NFArea Γ h Q ξ r 1 z) / 2 := by linarith
  rw [s8NFZeroth, abs_neg, abs_of_nonneg hnn]
  linarith

theorem s8NFFlux_norm_le {R c₁ c₂ γ₀ Λ r S0 S1 : ℝ} (hr : 0 < r) (hc₂ : 0 < c₂) (hγ₀ : 0 < γ₀)
    {h g : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    {Γ : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hΓ : s8FaceBonding R γ₀ Λ Γ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2)
    (hS0 : |section3NFData g Q ξ r 0 z| ≤ S0) (hS1 : |section3NFData g Q ξ r 1 z| ≤ S1) :
    ‖s8NFFlux Γ h g Q ξ r z‖ ≤ r * ((1 + c₂) / γ₀) * (S0 + S1) := by
  rw [s8NFFlux, s8NF_vert_norm]
  exact section3NF_p_abs_le hr (section3LocalChartLam_mem hr Q hz)
    (s8NFArea_bounds hr hc₂ hγ₀ hg hΓ Q hball hz 0) (s8NFArea_bounds hr hc₂ hγ₀ hg hΓ Q hball hz 1)
    hS0 hS1

theorem s8NFSource_abs_le {R c₁ c₂ γ₀ Λ r S0 S1 : ℝ} (hr : 0 < r) (hc₂ : 0 < c₂) (hγ₀ : 0 < γ₀)
    {h g : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hg : section3_graph_geometry R c₁ c₂ h)
    {Γ : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hΓ : s8FaceBonding R γ₀ Λ Γ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2)
    (hS0 : |section3NFData g Q ξ r 0 z| ≤ S0) (hS1 : |section3NFData g Q ξ r 1 z| ≤ S1) :
    |s8NFSource Γ h g Q ξ r z| ≤ (1 + c₂) / γ₀ * (S0 + S1) := by
  have h0 := s8NFArea_bounds hr hc₂ hγ₀ hg hΓ Q hball hz 0
  have h1 := s8NFArea_bounds hr hc₂ hγ₀ hg hΓ Q hball hz 1
  have hσ : 0 ≤ (1 + c₂) / γ₀ := h0.1.trans h0.2
  have a1 := abs_add_le (s8NFArea Γ h Q ξ r 0 z * section3NFData g Q ξ r 0 z)
    (s8NFArea Γ h Q ξ r 1 z * section3NFData g Q ξ r 1 z)
  rw [abs_mul, abs_mul, abs_of_nonneg h0.1, abs_of_nonneg h1.1] at a1
  have a2 := mul_le_mul h0.2 hS0 (abs_nonneg _) hσ
  have a3 := mul_le_mul h1.2 hS1 (abs_nonneg _) hσ
  rw [s8NFSource, abs_neg, abs_div, abs_two]
  have hnn : 0 ≤ (1 + c₂) / γ₀ * (S0 + S1) :=
    mul_nonneg hσ (add_nonneg ((abs_nonneg _).trans hS0) ((abs_nonneg _).trans hS1))
  linarith

theorem s8NFFlux_sub_le {R c₁ c₂ γ₀ Λ r S0 S1 H0 H1 : ℝ} (β : ℝ≥0) (hr : 0 < r) (hc₂ : 0 < c₂)
    (hγ₀ : 0 < γ₀) {h g : Fin 2 → Section4FlatteningE (n - 1) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h)
    {Γ : Fin 2 → Section4FlatteningE (n - 1) → ℝ} (hΓ : s8FaceBonding R γ₀ Λ Γ)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ξ : Section4FlatteningE (n - 1)} (hball : Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R)
    {z y : Section4FlatteningE n} (hz : z ∈ section3LocalChartSlab Q r 2)
    (hy : y ∈ section3LocalChartSlab Q r 2)
    (hS0 : |section3NFData g Q ξ r 0 z| ≤ S0) (hS1 : |section3NFData g Q ξ r 1 z| ≤ S1)
    (hH0 : |section3NFData g Q ξ r 0 z - section3NFData g Q ξ r 0 y| ≤
      H0 * ‖z - y‖ ^ (β : ℝ))
    (hH1 : |section3NFData g Q ξ r 1 z - section3NFData g Q ξ r 1 y| ≤
      H1 * ‖z - y‖ ^ (β : ℝ)) :
    ‖s8NFFlux Γ h g Q ξ r z - s8NFFlux Γ h g Q ξ r y‖ ≤
      ((1 + c₂) / γ₀ / 2 + (c₂ / γ₀ + (1 + c₂) * Λ / γ₀ ^ 2) * r ^ 2) * (S0 + S1) * ‖z - y‖ +
        r * ((1 + c₂) / γ₀) * (H0 + H1) * ‖z - y‖ ^ (β : ℝ) := by
  rw [s8NFFlux, s8NFFlux, s8NF_vert_sub_norm]
  exact section3NF_p_sub_le hr (norm_nonneg (z - y)) (section3LocalChartLam_mem hr Q hy)
    (section3LocalChartLam_sub_abs_le hr Q z y)
    (s8NFArea_bounds hr hc₂ hγ₀ hg hΓ Q hball hz 0) (s8NFArea_bounds hr hc₂ hγ₀ hg hΓ Q hball hz 1)
    (s8NFArea_bounds hr hc₂ hγ₀ hg hΓ Q hball hy 0) (s8NFArea_bounds hr hc₂ hγ₀ hg hΓ Q hball hy 1)
    (s8NFArea_sub_le hr hc₂ hγ₀ hg hΓ Q hball hz hy 0)
    (s8NFArea_sub_le hr hc₂ hγ₀ hg hΓ Q hball hz hy 1) hS0 hS1 hH0 hH1

/-- Constant bookkeeping for the Hölder bound of the flux (variant of `section3NF_arith_holder`). -/
theorem s8NF_arith_holder {σ L r R S0 S1 H0 H1 d e : ℝ} (hσ : 0 ≤ σ) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hrR : r ≤ R / 2) (hS0 : 0 ≤ S0) (hS1 : 0 ≤ S1) (hH0 : 0 ≤ H0) (hH1 : 0 ≤ H1) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hdX : d ≤ (4 + R) * e) :
    (σ / 2 + L * r ^ 2) * (S0 + S1) * d + r * σ * (H0 + H1) * e ≤
      ((σ / 2 + L * (R / 2) ^ 2) * (4 + R) + R / 2 * σ) * (S0 + H0 + (S1 + H1)) * e := by
  have hR : 0 ≤ R := by linarith
  have hr2 : r ^ 2 ≤ (R / 2) ^ 2 := pow_le_pow_left₀ hr hrR 2
  have h1 : (σ / 2 + L * r ^ 2) * (S0 + S1) * d ≤
      (σ / 2 + L * (R / 2) ^ 2) * (S0 + S1) * ((4 + R) * e) := by
    gcongr
  have h2 : r * σ * (H0 + H1) * e ≤ R / 2 * σ * (H0 + H1) * e := by
    gcongr
  have ha : 0 ≤ (σ / 2 + L * (R / 2) ^ 2) * (4 + R) * e := by positivity
  have hb : 0 ≤ R / 2 * σ * e := by positivity
  have h3 : (σ / 2 + L * (R / 2) ^ 2) * (S0 + S1) * ((4 + R) * e) + R / 2 * σ * (H0 + H1) * e ≤
      ((σ / 2 + L * (R / 2) ^ 2) * (4 + R) + R / 2 * σ) * (S0 + H0 + (S1 + H1)) * e := by
    nlinarith
  linarith

end S8NFBounds

end PaperFormalization.Internal

end
