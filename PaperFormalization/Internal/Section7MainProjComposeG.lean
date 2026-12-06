module

public import PaperFormalization.Internal.Section7MainProjStatements
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperFormalization.Internal.Section7MainProjComposeAux
public import PaperFormalization.Internal.Section7MainProjPolar
public import PaperFormalization.Internal.Section7MainProjSphere
public import PaperFormalization.Internal.Section7MainProjTest
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.ByContra

/-! # The first-mode projection part 2: the forcing mode `g` and the cancellation of the linear part

`g(r) + γ⁻¹ r s₁ c² = ∫ (G(rξ) + γ⁻¹⟪s, rξ⟫) ξ₁ dP`, hence `|g + γ⁻¹ r s₁ c²| ≤ C(ε+r²) + C r^{1+β}`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section7_proj_compose_g (n : ℕ) (hn : 2 ≤ n) (ε γ C β c2 M : ℝ)
    (s : EuclideanSpace ℝ (Fin (n - 1))) (G : EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hGm : StronglyMeasurable G) (hγ : 0 < γ) (hC : 0 ≤ C)
    (hmom : ∀ v : EuclideanSpace ℝ (Fin (n - 1)),
      ∫ ξ, inner ℝ v ξ * ξ (t7j1 n hn) ∂(t7pP n hn) = v (t7j1 n hn) * c2)
    (hbdG : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
      |G t + γ⁻¹ * inner ℝ s t| ≤ C * (ε + ‖t‖ ^ 2) + C * ‖t‖ ^ (1 + β))
    (hM : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, |G t| ≤ M) :
    ∀ r ∈ Ioo (0 : ℝ) 1,
      |t7p_mode n hn G r + γ⁻¹ * r * (s (t7j1 n hn) * c2)| ≤ C * (ε + r ^ 2) + C * r ^ (1 + β) := by
  intro r hr
  have := section7_proj_isProb n hn
  have hnorm : ∀ᵐ θ ∂(t7pP n hn), ‖θ‖ = 1 := section7_proj_sphere_ae_norm (n - 1) (by omega)
  have hin : ∀ θ : EuclideanSpace ℝ (Fin (n - 1)), ‖θ‖ = 1 →
      r • θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 := by
    intro θ hθ
    rw [mem_ball_zero_iff, section7_proj_norm_smul_sphere r hr.1 θ hθ]
    exact hr.2
  have hj1 : ∀ θ : EuclideanSpace ℝ (Fin (n - 1)), ‖θ‖ = 1 → |θ (t7j1 n hn)| ≤ 1 := by
    intro θ hθ
    have h2 := section7_proj_coord_abs_le (t7j1 n hn) θ
    rwa [hθ] at h2
  have hcm : Measurable (fun θ : EuclideanSpace ℝ (Fin (n - 1)) => θ (t7j1 n hn)) :=
    (section7_proj_coord_contDiff _).continuous.measurable
  have hI1 : Integrable (fun θ => G (r • θ) * θ (t7j1 n hn)) (t7pP n hn) := by
    refine section7_proj_sphere_integrable _ hnorm _
      ((hGm.measurable.comp (continuous_const_smul r).measurable).mul hcm) M ?_
    intro θ hθ
    rw [abs_mul]
    have h1 := hM _ (hin θ hθ)
    calc |G (r • θ)| * |θ (t7j1 n hn)| ≤ |G (r • θ)| * 1 :=
          mul_le_mul_of_nonneg_left (hj1 θ hθ) (abs_nonneg _)
      _ ≤ M := by linarith
  have hI2 : Integrable (fun θ : EuclideanSpace ℝ (Fin (n - 1)) => inner ℝ s θ * θ (t7j1 n hn))
      (t7pP n hn) := by
    refine section7_proj_sphere_integrable _ hnorm _
      ((Measurable.inner measurable_const measurable_id).mul hcm) ‖s‖ ?_
    intro θ hθ
    rw [abs_mul]
    have h1 := abs_real_inner_le_norm s θ
    rw [hθ] at h1
    calc |inner ℝ s θ| * |θ (t7j1 n hn)| ≤ ‖s‖ * 1 * 1 :=
          mul_le_mul h1 (hj1 θ hθ) (abs_nonneg _) (by positivity)
      _ = ‖s‖ := by ring
  have h3 : ∀ θ : EuclideanSpace ℝ (Fin (n - 1)),
      (G (r • θ) + γ⁻¹ * inner ℝ s (r • θ)) * θ (t7j1 n hn) =
        G (r • θ) * θ (t7j1 n hn) + (γ⁻¹ * r) * (inner ℝ s θ * θ (t7j1 n hn)) := by
    intro θ
    rw [real_inner_smul_right]
    ring
  have heq : t7p_mode n hn G r + γ⁻¹ * r * (s (t7j1 n hn) * c2) =
      ∫ θ, (G (r • θ) + γ⁻¹ * inner ℝ s (r • θ)) * θ (t7j1 n hn) ∂(t7pP n hn) := by
    simp_rw [h3]
    rw [integral_add hI1 (hI2.const_mul _), integral_const_mul, hmom s]
    rfl
  rw [heq]
  refine section7_proj_sphere_abs_le n hn _ _ ?_
  intro θ hθ
  have h1 := hbdG _ (hin θ hθ)
  rw [section7_proj_norm_smul_sphere r hr.1 θ hθ] at h1
  rw [abs_mul]
  have hnn : 0 ≤ C * (ε + r ^ 2) + C * r ^ (1 + β) := (abs_nonneg _).trans h1
  calc |G (r • θ) + γ⁻¹ * inner ℝ s (r • θ)| * |θ (t7j1 n hn)| ≤
        (C * (ε + r ^ 2) + C * r ^ (1 + β)) * 1 := mul_le_mul h1 (hj1 θ hθ) (abs_nonneg _) hnn
    _ = _ := mul_one _

end PaperFormalization.Internal

end
