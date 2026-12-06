module

public import PaperFormalization.Internal.Section8SetupStatements
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Section 8 thin-regime setup: the Γ-weighted affine coefficients

`section8_affine_coefficients : A52.s8_affine_coefficients_statement` (pattern
`section5_affine_coefficient_cancellation`): `gNewᵢ(0) = 0` for the coefficients `s8AffineCoeff` (2×2 system with
determinant `ε + Γ₀(0) + Γ₁(0)`) and the Γ-weighted cancellation identity. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal Topology

open PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

/-- The subtracted datum at `t = 0` when the graph vanishes to first order at `0`. -/
theorem section8_affine_datum_zero {d : ℕ} (ε A bn : ℝ) (b : EuclideanSpace ℝ (Fin d))
    (Γ g h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin 2) (h0 : h i 0 = 0)
    (hd : HasFDerivAt (h i) (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0) :
    s8AffineDatum ε A bn b Γ g h i 0 =
      g i 0 - A - bn * (if i = 0 then ε / 2 else -ε / 2) - Γ i 0 * (if i = 0 then bn else -bn) := by
  have hf : fderiv ℝ (h i) 0 = 0 := hd.fderiv
  have hg : gradient (h i) 0 = 0 := by simp [gradient, hf]
  unfold s8AffineDatum
  rw [h0, hg, hf]
  split_ifs <;> simp

/-- Coefficient cancellation: `gNewᵢ(0) = 0` and the Γ-weighted cancellation identity. -/
theorem section8_affine_coefficients : s8_affine_coefficients_statement := by
  intro d ε μ γbar Γ g h hε hγbar hΓ0 hΓ1 hh
  dsimp only
  have hden : ε + Γ 0 0 + Γ 1 0 ≠ 0 := by positivity
  refine ⟨fun i => ?_, fun hne => ?_, fun heq => ?_⟩
  · rw [section8_affine_datum_zero ε _ _ _ Γ g h i (hh i).1 (hh i).2]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [s8AffineCoeff, ite_true]
      field_simp
      ring
    · simp only [s8AffineCoeff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
      field_simp
      ring
  · have hk : 2 * μ - 2 * γbar⁻¹ ≠ 0 := by
      have h1 : μ * γbar - 1 ≠ 0 := sub_ne_zero.mpr hne
      have h2 : 2 * μ - 2 * γbar⁻¹ = 2 * γbar⁻¹ * (μ * γbar - 1) := by
        field_simp
      rw [h2]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero hγbar.ne')) h1
    simp only [s8AffineCoeff]
    rw [ite_cond_eq_false _ _ (eq_false hne), smul_smul, mul_neg, mul_inv_cancel₀ hk, neg_smul, one_smul]
    abel
  · simp only [s8AffineCoeff]
    rw [ite_cond_eq_true _ _ (eq_true heq)]

end PaperFormalization.Internal

end
