module

public import PaperFormalization.Internal.Section5AffineForcingGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Real-number estimates for the affine forcing bounds (Section 5, N06)

The explicit constants of the noncritical branch, the algebraic identity for the forcing built from
the normal factor, and a four-term triangle inequality. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

theorem section5_af_noncrit_arith {γ R β σ P Kd Bn Bb Aq M0 M1 BX T0 T1 bn h0 h1 pΔ Z : ℝ}
    (hγ : 0 < γ) (hP : 0 ≤ P) (hPR : P ≤ R) (hβ : 0 ≤ β) (hβσ : β ≤ σ)
    (_hKd : 0 ≤ Kd) (hBn : 0 ≤ Bn) (hBb : 0 ≤ Bb) (hA : 0 ≤ Aq) (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (hBX : 0 ≤ BX) (hσ1 : σ ≤ 1)
    (hT0 : |T0| ≤ Kd * P ^ (1 + β)) (hT1 : |T1| ≤ Kd * P ^ (1 + β)) (hbn : |bn| ≤ Bn)
    (hh0 : |h0| ≤ M0 * P ^ 2) (hh1 : |h1| ≤ M1 * P ^ 2)
    (hp : |pΔ| ≤ Bb * (Aq * P ^ (1 + σ)))
    (hZ : |Z| ≤ (M0 ^ 2 + M1 ^ 2) / 2 * BX * P ^ 2) :
    |-γ⁻¹ * (T0 + T1 - bn * (h0 + h1) + γ * pΔ + Z)| ≤
      γ⁻¹ * (2 * Kd + Bn * (M0 + M1) * R ^ (1 - β) + γ * Bb * Aq * R ^ (σ - β) +
        (M0 ^ 2 + M1 ^ 2) / 2 * BX * R ^ (1 - β)) * P ^ (1 + β) := by
  have hq : 0 ≤ P ^ (1 + β) := Real.rpow_nonneg hP _
  have hP2 : P ^ 2 ≤ R ^ (1 - β) * P ^ (1 + β) := by
    have := section5_af_pow_le (P := P) (R := R) (a := 1 + β) (b := 2) hP hPR (by linarith)
      (by linarith)
    rw [Real.rpow_two, show (2 : ℝ) - (1 + β) = 1 - β by ring] at this
    exact this
  have hP3 : P ^ (1 + σ) ≤ R ^ (σ - β) * P ^ (1 + β) := by
    have := section5_af_pow_le (P := P) (R := R) (a := 1 + β) (b := 1 + σ) hP hPR
      (by linarith) (by linarith)
    rwa [show (1 + σ) - (1 + β) = σ - β by ring] at this
  have hR : 0 ≤ R := hP.trans hPR
  have hr1 : 0 ≤ R ^ (1 - β) := Real.rpow_nonneg hR _
  have hr2 : 0 ≤ R ^ (σ - β) := Real.rpow_nonneg hR _
  have a1 : |bn * (h0 + h1)| ≤ Bn * ((M0 + M1) * P ^ 2) := by
    rw [abs_mul]
    refine mul_le_mul hbn ((abs_add_le _ _).trans ?_) (abs_nonneg _) hBn
    linarith
  have a2 : |γ * pΔ| ≤ γ * (Bb * (Aq * P ^ (1 + σ))) := by
    rw [abs_mul, abs_of_pos hγ]; exact mul_le_mul_of_nonneg_left hp hγ.le
  have hT0' := abs_le.1 hT0
  have hT1' := abs_le.1 hT1
  have a1' := abs_le.1 a1
  have a2' := abs_le.1 a2
  have hZ' := abs_le.1 hZ
  have f1 : Bn * ((M0 + M1) * P ^ 2) ≤ Bn * (M0 + M1) * R ^ (1 - β) * P ^ (1 + β) := by
    have := mul_le_mul_of_nonneg_left hP2 (mul_nonneg hBn (add_nonneg hM0 hM1))
    linarith
  have f2 : γ * (Bb * (Aq * P ^ (1 + σ))) ≤ γ * Bb * Aq * R ^ (σ - β) * P ^ (1 + β) := by
    have := mul_le_mul_of_nonneg_left hP3 (mul_nonneg (mul_nonneg hγ.le hBb) hA)
    linarith
  have f3 : (M0 ^ 2 + M1 ^ 2) / 2 * BX * P ^ 2 ≤
      (M0 ^ 2 + M1 ^ 2) / 2 * BX * R ^ (1 - β) * P ^ (1 + β) := by
    have hc : 0 ≤ (M0 ^ 2 + M1 ^ 2) / 2 * BX := by positivity
    have := mul_le_mul_of_nonneg_left hP2 hc
    linarith
  have hfin : |T0 + T1 - bn * (h0 + h1) + γ * pΔ + Z| ≤
      (2 * Kd + Bn * (M0 + M1) * R ^ (1 - β) + γ * Bb * Aq * R ^ (σ - β) +
        (M0 ^ 2 + M1 ^ 2) / 2 * BX * R ^ (1 - β)) * P ^ (1 + β) := by
    rw [abs_le]
    constructor <;> linarith [hT0'.1, hT0'.2, hT1'.1, hT1'.2, a1'.1, a1'.2, a2'.1, a2'.2,
      hZ'.1, hZ'.2]
  rw [abs_mul, abs_neg, abs_of_pos (inv_pos.2 hγ)]
  calc _ ≤ γ⁻¹ * ((2 * Kd + Bn * (M0 + M1) * R ^ (1 - β) + γ * Bb * Aq * R ^ (σ - β) +
        (M0 ^ 2 + M1 ^ 2) / 2 * BX * R ^ (1 - β)) * P ^ (1 + β)) :=
        mul_le_mul_of_nonneg_left hfin (inv_pos.2 hγ).le
    _ = _ := by ring

theorem section5_af_G2_identity (γ s0 s1 X0 X1 p0 p1 bn : ℝ) (hγ : γ ≠ 0)
    (hs0 : s0 ≠ 0) (hs1 : s1 ≠ 0) :
    -γ⁻¹ * s0 * (X0 - γ * ((-p0 + bn) / s0)) - γ⁻¹ * s1 * (X1 - γ * ((p1 - bn) / s1))
      = -γ⁻¹ * ((X0 + X1 + γ * (p0 - p1)) + ((s0 - 1) * X0 + (s1 - 1) * X1)) := by
  field_simp
  ring

theorem section5_af_abs4 {x a b c d B₁ B₂ B₃ B₄ : ℝ} (hx : x = a + b + c + d)
    (ha : |a| ≤ B₁) (hb : |b| ≤ B₂) (hc : |c| ≤ B₃) (hd : |d| ≤ B₄) :
    |x| ≤ B₁ + B₂ + B₃ + B₄ := by
  rw [abs_le] at *
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2]

end PaperFormalization.Internal

end
