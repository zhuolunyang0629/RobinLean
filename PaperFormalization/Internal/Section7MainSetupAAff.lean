module

public import PaperFormalization.Internal.Section7MainSetupAStatements

/-! # Theorem 1.2, setup core: affine coefficients

The affine coefficients at `μ = 1` when `gᵢ(0) = 0`: `A = bN = 0`, the tangential coefficient by cases on
resonance, and `gNew(0) = 0` when `hᵢ(0) = 0`, `Dhᵢ(0) = 0`. -/

set_option autoImplicit false

@[expose] public section

open PaperFormalization PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section7_t7_setupA_aff : t7_setupA_aff_statement := by
  intro d ε γ hε hγ g hg hg0
  have hA : (section5AffineCoefficients ε 1 γ hε one_pos hγ g hg).1 = 0 := by
    simp [section5AffineCoefficients, hg0]
  have hN : (section5AffineCoefficients ε 1 γ hε one_pos hγ g hg).2.2 = 0 := by
    simp [section5AffineCoefficients, hg0]
  refine ⟨hA, hN, ?_, ?_, ?_⟩
  · intro h1
    simp [section5AffineCoefficients, h1]
  · intro h1
    simp [section5AffineCoefficients, h1]
  · intro h hh i
    have hgr : gradient (h i) 0 = 0 := by
      unfold gradient
      rw [(hh i).2.fderiv]
      simp
    simp only [t7aGNew, hA, hN, hg0, (hh i).1, hgr, inner_zero_right]
    simp

end PaperFormalization.Internal

end
