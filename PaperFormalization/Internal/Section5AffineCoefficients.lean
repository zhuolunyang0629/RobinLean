module

public import PaperFormalization.Frozen.Section5AffineCoefficients
public import Mathlib.Tactic

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

open PaperFormalization.Section5

theorem section5_affine_coefficient_cancellation : ∀ (d : ℕ) (ε μ γ : ℝ)
    (hε : 0 < ε) (hμ : 0 < μ) (hγ : 0 < γ) (g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : ∀ i, DifferentiableAt ℝ (g i) 0),
  let c := section5AffineCoefficients ε μ γ hε hμ hγ g hg
  g 0 0 - c.1 - c.2.2 * (ε / 2) - γ * c.2.2 = 0 ∧
  g 1 0 - c.1 + c.2.2 * (ε / 2) + γ * c.2.2 = 0 ∧
  (μ * γ ≠ 1 → gradient (g 0) 0 + gradient (g 1) 0 + (2 * (μ * γ - 1)) • c.2.1 = 0) ∧
  (μ * γ = 1 → c.2.1 = 0) := by
  intro d ε μ γ hε hμ hγ g hg
  constructor
  · dsimp [section5AffineCoefficients]
    field_simp
    ring
  constructor
  · dsimp [section5AffineCoefficients]
    field_simp
    ring
  constructor
  · intro hne
    dsimp [section5AffineCoefficients]
    rw [if_neg hne]
    have hden : 2 * (μ * γ - 1) ≠ 0 :=
      mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)
    have hcoeff :
        (2 * (μ * γ - 1)) * (-1 / (2 * (μ * γ - 1))) = -1 := by
      field_simp [hden]
    calc
      gradient (g 0) 0 + gradient (g 1) 0 +
          (2 * (μ * γ - 1)) •
            ((-1 / (2 * (μ * γ - 1))) • (gradient (g 0) 0 + gradient (g 1) 0)) =
          gradient (g 0) 0 + gradient (g 1) 0 +
            (-1 : ℝ) • (gradient (g 0) 0 + gradient (g 1) 0) := by
        rw [smul_smul, hcoeff]
      _ = 0 := by
        simp only [neg_one_smul]
        abel
  · intro heq
    dsimp [section5AffineCoefficients]
    rw [if_pos heq]

end PaperFormalization.Internal

end
