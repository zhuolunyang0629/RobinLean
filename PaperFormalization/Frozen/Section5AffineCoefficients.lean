module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # Physical-coordinate affine subtraction coefficients

Used in the reduction of Lemma 5.6 (Section 5).
-/

set_option autoImplicit false

@[expose] public section


namespace PaperFormalization.Section5

noncomputable def section5AffineCoefficients {d : ℕ}
    (ε μ γ : ℝ) (_hε : 0 < ε) (_hμ : 0 < μ) (_hγ : 0 < γ)
    (g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (_hg : ∀ i, DifferentiableAt ℝ (g i) 0) :
    ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) :=
  letI : Decidable (μ * γ = 1) := Classical.propDecidable (μ * γ = 1)
  ((g 0 0 + g 1 0) / 2,
    ((if μ * γ = 1 then 0 else
        (-1 / (2 * (μ * γ - 1))) • (gradient (g 0) 0 + gradient (g 1) 0)),
      (g 0 0 - g 1 0) / (2 * γ + ε)))

end PaperFormalization.Section5

end
