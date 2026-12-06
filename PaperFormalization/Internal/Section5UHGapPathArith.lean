module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Section 5 (Lemma 5.5): scalar inequalities for flattened paths

Mean value inequality along a differentiable path, and the elementary inequalities used for the
relative height and the vertical speed of the flattened straight path in the gap. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- Mean value inequality along a differentiable path `γ : [0, 1] → E`. -/
theorem section5_uh_abs_sub_le_of_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} {γ γ' : ℝ → E} {L M : ℝ} (hL : 0 ≤ L)
    (hγ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' τ) τ)
    (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ v (γ τ) ∧ ‖fderiv ℝ v (γ τ)‖ ≤ L)
    (hM : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖γ' τ‖ ≤ M) :
    |v (γ 1) - v (γ 0)| ≤ L * M := by
  have hderiv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun τ => v (γ τ))
      (fderiv ℝ v (γ τ) (γ' τ)) (Set.Icc 0 1) τ := fun τ hτ =>
    ((hv τ hτ).1.hasFDerivAt.comp_hasDerivAt τ (hγ τ hτ)).hasDerivWithinAt
  have hbound : ∀ τ ∈ Set.Ico (0 : ℝ) 1, ‖fderiv ℝ v (γ τ) (γ' τ)‖ ≤ L * M := by
    intro τ hτ
    have hτ' := Set.Ico_subset_Icc_self hτ
    exact ((fderiv ℝ v (γ τ)).le_opNorm _).trans
      (mul_le_mul (hv τ hτ').2 (hM τ hτ') (norm_nonneg _) hL)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
  rwa [Real.norm_eq_abs] at h

/-- A relative height in `(0, 1)` gives a point strictly inside the gap. -/
theorem section5_uh_flat_height_mem {ε h₀ h₁ σ : ℝ} (hδ : 0 < ε + h₀ - h₁) (hσ0 : 0 < σ)
    (hσ1 : σ < 1) :
    -ε / 2 + h₁ < (h₁ - ε / 2) + σ * (ε + h₀ - h₁) ∧
      (h₁ - ε / 2) + σ * (ε + h₀ - h₁) < ε / 2 + h₀ := by
  have h1 := mul_pos hσ0 hδ
  have h2 := mul_pos (sub_pos.2 hσ1) hδ
  have e : (1 - σ) * (ε + h₀ - h₁) = (ε + h₀ - h₁) - σ * (ε + h₀ - h₁) := by ring
  constructor
  · linarith
  · linarith

/-- Pointwise bound for the vertical speed of the flattened path. -/
theorem section5_uh_flat_speed_le {c₂ D Λ B δτ σ Δσ d₀ d₁ : ℝ}
    (hd₀ : |d₀| ≤ c₂ * D) (hd₁ : |d₁| ≤ c₂ * D) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hδτ : 0 < δτ)
    (hB : |Δσ| * δτ ≤ Λ * B) :
    |d₁ + (Δσ * δτ + σ * (d₀ - d₁))| ≤ 3 * c₂ * D + Λ * B := by
  obtain ⟨a0, a0'⟩ := abs_le.mp hd₀
  obtain ⟨a1, a1'⟩ := abs_le.mp hd₁
  have hA : |Δσ * δτ| ≤ Λ * B := by rw [abs_mul, abs_of_pos hδτ]; exact hB
  obtain ⟨b0, b0'⟩ := abs_le.mp hA
  have hE : |d₀ - d₁| ≤ 2 * c₂ * D := abs_le.mpr ⟨by linarith, by linarith⟩
  have hC : |σ * (d₀ - d₁)| ≤ 2 * c₂ * D := by
    rw [abs_mul, abs_of_pos hσ0]
    calc σ * |d₀ - d₁| ≤ 1 * |d₀ - d₁| := mul_le_mul_of_nonneg_right hσ1.le (abs_nonneg _)
      _ ≤ 2 * c₂ * D := by linarith
  obtain ⟨c0, c0'⟩ := abs_le.mp hC
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Relative heights: `δ_u |σ_w - σ_u| ≤ |Δs| + 3 c₂ ‖Δt‖` when the graphs move by at most
`c₂ ‖Δt‖`. -/
theorem section5_uh_relative_height_diff {ε c₂ D us ws u0 u1 w0 w1 σu σw : ℝ}
    (hδu : 0 < ε + u0 - u1) (hσw0 : 0 < σw) (hσw1 : σw < 1)
    (hσu : σu * (ε + u0 - u1) = us - (u1 - ε / 2))
    (hσw : σw * (ε + w0 - w1) = ws - (w1 - ε / 2))
    (hl0 : |w0 - u0| ≤ c₂ * D) (hl1 : |w1 - u1| ≤ c₂ * D) :
    (ε + u0 - u1) * |σw - σu| ≤ |ws - us| + 3 * c₂ * D := by
  have hkey : (ε + u0 - u1) * (σw - σu) =
      σw * ((ε + u0 - u1) - (ε + w0 - w1)) + ((ws - us) - (w1 - u1)) := by
    linear_combination hσw - hσu
  obtain ⟨p0, p0'⟩ := abs_le.mp hl0
  obtain ⟨p1, p1'⟩ := abs_le.mp hl1
  have hdiff : |(ε + u0 - u1) - (ε + w0 - w1)| ≤ 2 * c₂ * D :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hA : |σw * ((ε + u0 - u1) - (ε + w0 - w1))| ≤ 2 * c₂ * D := by
    rw [abs_mul, abs_of_pos hσw0]
    calc σw * |(ε + u0 - u1) - (ε + w0 - w1)| ≤ 1 * |(ε + u0 - u1) - (ε + w0 - w1)| :=
          mul_le_mul_of_nonneg_right hσw1.le (abs_nonneg _)
      _ ≤ 2 * c₂ * D := by linarith
  obtain ⟨q0, q0'⟩ := abs_le.mp hA
  have hs := neg_abs_le (ws - us)
  have hs' := le_abs_self (ws - us)
  calc (ε + u0 - u1) * |σw - σu| = |(ε + u0 - u1) * (σw - σu)| := by
        rw [abs_mul, abs_of_pos hδu]
    _ ≤ |ws - us| + 3 * c₂ * D := by
        rw [hkey]
        exact abs_le.mpr ⟨by linarith, by linarith⟩

end PaperFormalization.Internal
