module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- Constant bookkeeping for the Lipschitz bound of the normalized datum. -/
theorem section5_aff_const_le (L cT γ Mi Mx bn bb : ℝ) (hL : 0 ≤ L) (hcT : 0 ≤ cT) (hγ : 0 < γ)
    (hMi : 0 ≤ Mi) (hMx : Mi ≤ Mx) (hbb : 0 ≤ bb) (hbb' : bb ≤ cT * L) (hbn : 0 ≤ bn)
    (hbn' : bn ≤ 1 / γ) :
    L + bb + bn * Mi + γ * (bb * Mi + (bb * Mi + bn) * Mi) ≤
      (1 + cT + γ * cT * Mx + γ * cT * Mx ^ 2 + Mx / γ + Mx + 1 / γ) * (L + 1) := by
  have hMx0 : 0 ≤ Mx := hMi.trans hMx
  have hγ1 : 0 ≤ 1 / γ := by positivity
  have e1 : bb * Mi ≤ cT * L * Mx := mul_le_mul hbb' hMx hMi (mul_nonneg hcT hL)
  have e2 : bn * Mi ≤ (1 / γ) * Mx := mul_le_mul hbn' hMx hMi hγ1
  have e3 : bb * Mi * Mi ≤ cT * L * Mx * Mx :=
    mul_le_mul e1 hMx hMi (mul_nonneg (mul_nonneg hcT hL) hMx0)
  have e4 : γ * (bn * Mi) ≤ Mx := by
    calc γ * (bn * Mi) ≤ γ * ((1 / γ) * Mx) := mul_le_mul_of_nonneg_left e2 hγ.le
      _ = Mx := by field_simp
  have e5 : γ * (bb * Mi + (bb * Mi + bn) * Mi) =
      γ * (bb * Mi) + γ * (bb * Mi * Mi) + γ * (bn * Mi) := by ring
  have f1 : γ * (bb * Mi) ≤ γ * (cT * L * Mx) := mul_le_mul_of_nonneg_left e1 hγ.le
  have f2 : γ * (bb * Mi * Mi) ≤ γ * (cT * L * Mx * Mx) := mul_le_mul_of_nonneg_left e3 hγ.le
  have hex : (1 + cT + γ * cT * Mx + γ * cT * Mx ^ 2 + Mx / γ + Mx + 1 / γ) * (L + 1) =
      L + cT * L + γ * (cT * L * Mx) + γ * (cT * L * Mx * Mx) + (Mx / γ + Mx) +
      (1 + cT + γ * cT * Mx + γ * cT * Mx ^ 2 + Mx / γ + Mx + 1 / γ - 1 - cT - γ * cT * Mx
        - γ * cT * Mx ^ 2) * L + (1 + cT + γ * cT * Mx + γ * cT * Mx ^ 2 + 1 / γ) := by
    ring
  have hrest : 0 ≤ (1 + cT + γ * cT * Mx + γ * cT * Mx ^ 2 + Mx / γ + Mx + 1 / γ - 1 - cT
      - γ * cT * Mx - γ * cT * Mx ^ 2) * L := by
    refine mul_nonneg ?_ hL
    have : 1 + cT + γ * cT * Mx + γ * cT * Mx ^ 2 + Mx / γ + Mx + 1 / γ - 1 - cT
      - γ * cT * Mx - γ * cT * Mx ^ 2 = Mx / γ + Mx + 1 / γ := by ring
    rw [this]; positivity
  have hconst : 0 ≤ 1 + cT + γ * cT * Mx + γ * cT * Mx ^ 2 + 1 / γ := by positivity
  have e6 : bn * Mi ≤ Mx / γ := by
    calc bn * Mi ≤ (1 / γ) * Mx := e2
      _ = Mx / γ := by ring
  rw [hex]
  nlinarith only [e1, e5, f1, f2, e4, e6, hrest, hconst, hbb']

end PaperFormalization.Internal

end
