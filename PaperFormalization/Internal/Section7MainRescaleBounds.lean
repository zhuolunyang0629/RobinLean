module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Theorem 1.2, rescaling: scalar inequalities (Section7MainRescaleBounds)

Real-number estimates for the dilation `t ↦ R t` of the Step-1 reduced package: the constants
`C R²`, `C R^{1+β}` are dominated by `C (1+R)³`. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

theorem t7_rescale_sq_le {R : ℝ} (hR : 0 < R) : R ^ 2 ≤ (1 + R) ^ 3 := by
  have h1 : R ≤ 1 + R := by linarith
  have h2 : 1 ≤ 1 + R := by linarith
  calc R ^ 2 ≤ (1 + R) ^ 2 := pow_le_pow_left₀ hR.le h1 2
    _ ≤ (1 + R) ^ 3 := pow_le_pow_right₀ h2 (by norm_num)

theorem t7_rescale_rpow_le {R β : ℝ} (hR : 0 < R) (hβ0 : 0 ≤ β) (hβ : β ≤ 1) :
    R ^ (1 + β) ≤ (1 + R) ^ 3 := by
  have h1 : R ≤ 1 + R := by linarith
  have h2 : 1 ≤ 1 + R := by linarith
  calc R ^ (1 + β) ≤ (1 + R) ^ (1 + β) := Real.rpow_le_rpow hR.le h1 (by linarith)
    _ ≤ (1 + R) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2 (by linarith)
    _ = (1 + R) ^ 2 := by norm_num
    _ ≤ (1 + R) ^ 3 := pow_le_pow_right₀ h2 (by norm_num)

/-- Forcing `F` bound after dilation. -/
theorem t7_rescale_F_bound {R ε C a x : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hε : 0 ≤ ε) (hx : x ≤ C * (R * a) * (ε + (R * a) ^ 2)) :
    R⁻¹ * x ≤ C * (1 + R) ^ 3 * a * (ε / R ^ 2 + a ^ 2) := by
  have h0 : R⁻¹ * x ≤ R⁻¹ * (C * (R * a) * (ε + (R * a) ^ 2)) :=
    mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hR.le)
  have h1 : R⁻¹ * (C * (R * a) * (ε + (R * a) ^ 2)) = (C * a * (ε / R ^ 2 + a ^ 2)) * R ^ 2 := by
    field_simp
  have h2 : 0 ≤ C * a * (ε / R ^ 2 + a ^ 2) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (t7_rescale_sq_le hR) h2
  exact h0.trans (h1.le.trans (h3.trans_eq (by ring)))

/-- Forcing `G` bound after dilation. -/
theorem t7_rescale_G_bound {R ε C β a g : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hε : 0 ≤ ε) (hβ0 : 0 ≤ β) (hβ : β ≤ 1)
    (hg : g ≤ C * (ε + (R * a) ^ 2) + C * (R * a) ^ (1 + β)) :
    g ≤ C * (1 + R) ^ 3 * (ε / R ^ 2 + a ^ 2) + C * (1 + R) ^ 3 * a ^ (1 + β) := by
  have e1 : C * (ε + (R * a) ^ 2) = (C * (ε / R ^ 2 + a ^ 2)) * R ^ 2 := by
    field_simp
  have e2 : (R * a) ^ (1 + β) = R ^ (1 + β) * a ^ (1 + β) := Real.mul_rpow hR.le ha
  have h2 : 0 ≤ C * (ε / R ^ 2 + a ^ 2) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (t7_rescale_sq_le hR) h2
  have h4 : 0 ≤ C * a ^ (1 + β) := by positivity
  have h5 := mul_le_mul_of_nonneg_left (t7_rescale_rpow_le hR hβ0 hβ) h4
  calc g ≤ _ := hg
    _ = (C * (ε / R ^ 2 + a ^ 2)) * R ^ 2 + (C * a ^ (1 + β)) * R ^ (1 + β) := by
        rw [e1, e2]; ring
    _ ≤ (C * (ε / R ^ 2 + a ^ 2)) * (1 + R) ^ 3 + (C * a ^ (1 + β)) * (1 + R) ^ 3 := by
        gcongr
    _ = _ := by ring

end PaperFormalization.Internal

end
