module

public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3DatumPatch
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

set_option autoImplicit false

public section

open scoped NNReal ENNReal

namespace PaperFormalization.Internal

theorem section5_legal_small_gap_scale : ∀ (d : ℕ) (R ε : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)),
    0 < R → 0 < ε → ε ≤ R ^ 2 / 16 → ‖ξ‖ ≤ R / 2 →
      ‖ξ‖ + 2 * Section3.section3Scale ε ξ < R := by
  intro d R ε ξ hR hε hεR hξ
  dsimp [Section3.section3Scale]
  have hrad : ε + ‖ξ‖ ^ 2 ≤ (3 * R / 4) ^ 2 := by
    have hprod : 0 ≤ (R / 2 - ‖ξ‖) * (R / 2 + ‖ξ‖) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  have hsqrt : Real.sqrt (ε + ‖ξ‖ ^ 2) ≤ 3 * R / 4 := by
    calc
      Real.sqrt (ε + ‖ξ‖ ^ 2) ≤ Real.sqrt ((3 * R / 4) ^ 2) := Real.sqrt_le_sqrt hrad
      _ = 3 * R / 4 := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith

end PaperFormalization.Internal

end
