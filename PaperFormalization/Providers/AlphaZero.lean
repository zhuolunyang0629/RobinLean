module

public import Mathlib.Analysis.Real.Sqrt

/-! Scalar quadratic-root tools for the two exponents in the paper.

The internal algebraic lemmas support the zero-mode exponent
statement. The provider theorem below does not import its frozen consumer.
-/

public section

namespace PaperFormalization.Internal

/-- The quadratic formula satisfies its equation when the discriminant is nonnegative. -/
theorem quadratic_root_identity (b c : ℝ) (h : 0 ≤ b ^ 2 + 4 * c) :
    let r := (-b + Real.sqrt (b ^ 2 + 4 * c)) / 2
    r ^ 2 + b * r = c := by
  dsimp only
  nlinarith only [Real.sq_sqrt h]

/-- With nonnegative linear coefficient and positive constant, this root is positive. -/
theorem quadratic_root_pos (b c : ℝ) (hb : 0 ≤ b) (hc : 0 < c) :
    0 < (-b + Real.sqrt (b ^ 2 + 4 * c)) / 2 := by
  have hs : b < Real.sqrt (b ^ 2 + 4 * c) :=
    (Real.lt_sqrt hb).2 (lt_add_of_pos_right _ (mul_pos (by norm_num) hc))
  exact div_pos (by linarith only [hs]) (by norm_num)

/-- Comparing the quadratic-formula expression with a positive threshold is polynomial. -/
theorem quadratic_root_lt_iff (b c t : ℝ) (hb : 0 ≤ b) (ht : 0 < t) :
    (-b + Real.sqrt (b ^ 2 + 4 * c)) / 2 < t ↔ c < t ^ 2 + b * t := by
  have hp : 0 < 2 * t + b := by linarith only [hb, ht]
  calc
    (-b + Real.sqrt (b ^ 2 + 4 * c)) / 2 < t ↔
        Real.sqrt (b ^ 2 + 4 * c) < 2 * t + b := by
      rw [div_lt_iff₀ (show (0 : ℝ) < 2 by norm_num)]
      constructor <;> intro h <;> linarith only [h]
    _ ↔ b ^ 2 + 4 * c < (2 * t + b) ^ 2 := Real.sqrt_lt' hp
    _ ↔ c < t ^ 2 + b * t := by
      constructor <;> intro h <;> nlinarith only [h]

end PaperFormalization.Internal

namespace PaperFormalization.Providers

/-- The complete zero-mode exponent assertion from the paper, with both formulas explicit. -/
theorem alpha0_result
    (n : ℕ) (hn : 2 ≤ n)
    (γ μ : ℝ) (hγ : 0 < γ) (hμ : 0 < μ) :
    let α : ℝ :=
      (-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 +
          4 * ((n : ℝ) - 2 + 2 / (μ * γ)))) / 2
    let α₀ : ℝ :=
      (-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γ))) / 2
    0 < α₀ ∧
      α₀ ≤ α ∧
      (α₀ = α ↔ n = 2) ∧
      (α₀ < 1 ↔ 2 / ((n : ℝ) * μ) < γ) := by
  dsimp only
  have hnR : (2 : ℝ) ≤ (n : ℝ) := (Nat.cast_le (α := ℝ)).2 hn
  have hn_pos : 0 < (n : ℝ) := by linarith only [hnR]
  have hbase : 0 ≤ (n : ℝ) - 1 := by linarith only [hnR]
  have hprod : 0 < μ * γ := mul_pos hμ hγ
  have hfrac : 0 < (2 : ℝ) / (μ * γ) := div_pos (by norm_num) hprod
  have hfactor : 4 * (2 / (μ * γ)) = (8 : ℝ) / (μ * γ) := by ring
  have hpos :
      0 < (-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γ))) / 2 := by
    rw [← hfactor]
    exact Internal.quadratic_root_pos ((n : ℝ) - 1) (2 / (μ * γ)) hbase hfrac
  have hdiscriminant :
      ((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ)) =
        ((n : ℝ) - 1) ^ 2 + 8 / (μ * γ) + 4 * ((n : ℝ) - 2) := by
    ring
  have hdisc_le :
      ((n : ℝ) - 1) ^ 2 + 8 / (μ * γ) ≤
        ((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ)) := by
    rw [hdiscriminant]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sub_nonneg.mpr hnR))
  have hdisc0_nonneg : 0 ≤ ((n : ℝ) - 1) ^ 2 + 8 / (μ * γ) :=
    add_nonneg (sq_nonneg _) (div_nonneg (by norm_num) hprod.le)
  have hdisc_nonneg :
      0 ≤ ((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ)) :=
    hdisc0_nonneg.trans hdisc_le
  refine ⟨hpos, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right
      (add_le_add le_rfl (Real.sqrt_le_sqrt hdisc_le)) (by norm_num)
  · constructor
    · intro h
      have hsqrt : Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γ)) =
          Real.sqrt (((n : ℝ) - 1) ^ 2 +
            4 * ((n : ℝ) - 2 + 2 / (μ * γ))) := by
        linarith only [h]
      have hdisc := (Real.sqrt_inj hdisc0_nonneg hdisc_nonneg).1 hsqrt
      rw [hdiscriminant] at hdisc
      have hn_eq : (n : ℝ) = 2 := by linarith only [hdisc]
      exact_mod_cast hn_eq
    · intro hn_eq
      have hn_eq_real : (n : ℝ) = 2 := by exact_mod_cast hn_eq
      have hdisc : ((n : ℝ) - 1) ^ 2 + 8 / (μ * γ) =
          ((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ)) := by
        rw [hdiscriminant, hn_eq_real]
        ring
      exact congrArg (fun d : ℝ => (-((n : ℝ) - 1) + Real.sqrt d) / 2) hdisc
  · have hcompare := Internal.quadratic_root_lt_iff
      ((n : ℝ) - 1) (2 / (μ * γ)) 1 hbase (by norm_num)
    rw [hfactor] at hcompare
    have hthreshold : (1 : ℝ) ^ 2 + ((n : ℝ) - 1) * 1 = (n : ℝ) := by ring
    rw [hthreshold] at hcompare
    have hproduct : (n : ℝ) * (μ * γ) = γ * ((n : ℝ) * μ) := by ring
    calc
      (-((n : ℝ) - 1) +
          Real.sqrt (((n : ℝ) - 1) ^ 2 + 8 / (μ * γ))) / 2 < 1 ↔
          2 / (μ * γ) < (n : ℝ) := hcompare
      _ ↔ 2 < (n : ℝ) * (μ * γ) := div_lt_iff₀ hprod
      _ ↔ 2 < γ * ((n : ℝ) * μ) := by rw [hproduct]
      _ ↔ 2 / ((n : ℝ) * μ) < γ := (div_lt_iff₀ (mul_pos hn_pos hμ)).symm

end PaperFormalization.Providers
