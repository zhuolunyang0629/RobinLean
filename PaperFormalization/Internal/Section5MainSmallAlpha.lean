module

public import Mathlib.Analysis.Real.Sqrt
public import PaperFormalization.Internal.Section5MainStatements2

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- The quadratic-root expression is below a positive threshold `t` iff `c < t² + b t`. -/
theorem section5_quad_root_lt_iff (b c t : ℝ) (hb : 0 ≤ b) (ht : 0 < t) :
    (-b + Real.sqrt (b ^ 2 + 4 * c)) / 2 < t ↔ c < t ^ 2 + b * t := by
  have hp : 0 < 2 * t + b := by linarith only [hb, ht]
  calc
    (-b + Real.sqrt (b ^ 2 + 4 * c)) / 2 < t ↔ Real.sqrt (b ^ 2 + 4 * c) < 2 * t + b := by
      constructor <;> intro h <;> linarith only [h]
    _ ↔ b ^ 2 + 4 * c < (2 * t + b) ^ 2 := Real.sqrt_lt' hp
    _ ↔ c < t ^ 2 + b * t := by constructor <;> intro h <;> nlinarith only [h]

/-- The quadratic-root expression is above a positive threshold `t` iff `t² + b t < c`. -/
theorem section5_quad_root_gt_iff (b c t : ℝ) (hb : 0 ≤ b) (ht : 0 < t) :
    t < (-b + Real.sqrt (b ^ 2 + 4 * c)) / 2 ↔ t ^ 2 + b * t < c := by
  have hp : 0 ≤ 2 * t + b := by linarith only [hb, ht]
  calc
    t < (-b + Real.sqrt (b ^ 2 + 4 * c)) / 2 ↔ 2 * t + b < Real.sqrt (b ^ 2 + 4 * c) := by
      constructor <;> intro h <;> linarith only [h]
    _ ↔ (2 * t + b) ^ 2 < b ^ 2 + 4 * c := Real.lt_sqrt hp
    _ ↔ t ^ 2 + b * t < c := by constructor <;> intro h <;> nlinarith only [h]

/-- The quadratic-root expression equals a positive threshold `t` iff `c = t² + b t`. -/
theorem section5_quad_root_eq_iff (b c t : ℝ) (hb : 0 ≤ b) (ht : 0 < t) :
    (-b + Real.sqrt (b ^ 2 + 4 * c)) / 2 = t ↔ c = t ^ 2 + b * t := by
  have h1 := section5_quad_root_lt_iff b c t hb ht
  have h2 := section5_quad_root_gt_iff b c t hb ht
  constructor
  · intro h
    have a1 : ¬ (-b + Real.sqrt (b ^ 2 + 4 * c)) / 2 < t := by rw [h]; exact lt_irrefl _
    have a2 : ¬ t < (-b + Real.sqrt (b ^ 2 + 4 * c)) / 2 := by rw [h]; exact lt_irrefl _
    exact le_antisymm (not_lt.mp (fun x => a2 (h2.mpr x))) (not_lt.mp (fun x => a1 (h1.mpr x)))
  · intro h
    exact le_antisymm (not_lt.mp (fun x => (lt_irrefl _) (h ▸ h2.mp x)))
      (not_lt.mp (fun x => (lt_irrefl _) (h ▸ h1.mp x)))

/-- SC. Regimes of `α(n, μγ)` and `α₀(n, μγ)`. -/
theorem section5_alpha_regimes : alpha_regimes_statement := by
  intro n hn μ γ hμ hγ
  dsimp only
  have hnR : (2 : ℝ) ≤ (n : ℝ) := (Nat.cast_le (α := ℝ)).2 hn
  have hprod : 0 < μ * γ := mul_pos hμ hγ
  have hfrac : 0 < (2 : ℝ) / (μ * γ) := div_pos (by norm_num) hprod
  have hb : 0 ≤ (n : ℝ) - 1 := by linarith only [hnR]
  have hnpos : 0 < (n : ℝ) := by linarith only [hnR]
  have hone : (0 : ℝ) < 1 := one_pos
  have e8 : (8 : ℝ) / (μ * γ) = 4 * (2 / (μ * γ)) := by ring
  rw [e8]
  have A1 := section5_quad_root_lt_iff ((n : ℝ) - 1) ((n : ℝ) - 2 + 2 / (μ * γ)) 1 hb hone
  have A2 := section5_quad_root_gt_iff ((n : ℝ) - 1) ((n : ℝ) - 2 + 2 / (μ * γ)) 1 hb hone
  have A3 := section5_quad_root_eq_iff ((n : ℝ) - 1) ((n : ℝ) - 2 + 2 / (μ * γ)) 1 hb hone
  have B1 := section5_quad_root_lt_iff ((n : ℝ) - 1) (2 / (μ * γ)) 1 hb hone
  have c1 : (1 : ℝ) ^ 2 + ((n : ℝ) - 1) * 1 = (n : ℝ) := by ring
  rw [c1] at A1 A2 A3 B1
  have hpos1 : 0 < ((-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 +
      4 * ((n : ℝ) - 2 + 2 / (μ * γ)))) / 2) := by
    have hs : (n : ℝ) - 1 < Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ))) :=
      (Real.lt_sqrt hb).2 (lt_add_of_pos_right _ (mul_pos (by norm_num)
        (by linarith only [hnR, hfrac])))
    exact div_pos (by linarith only [hs]) (by norm_num)
  have hpos2 : 0 < ((-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 +
      4 * (2 / (μ * γ)))) / 2) := by
    have hs : (n : ℝ) - 1 < Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * (2 / (μ * γ))) :=
      (Real.lt_sqrt hb).2 (lt_add_of_pos_right _ (mul_pos (by norm_num) hfrac))
    exact div_pos (by linarith only [hs]) (by norm_num)
  -- comparisons of `γ` with `1 / μ`
  have r1 : γ < 1 / μ ↔ μ * γ < 1 := by
    rw [lt_div_iff₀ hμ]; constructor <;> intro h <;> linarith only [h]
  have r2 : 1 / μ < γ ↔ 1 < μ * γ := by
    rw [div_lt_iff₀ hμ]; constructor <;> intro h <;> linarith only [h]
  have r3 : γ = 1 / μ ↔ μ * γ = 1 := by
    rw [eq_div_iff hμ.ne']; constructor <;> intro h <;> linarith only [h]
  have s1 : μ * γ < 1 ↔ 2 < 2 / (μ * γ) := by
    rw [lt_div_iff₀ hprod]; constructor <;> intro h <;> linarith only [h]
  have s2 : 1 < μ * γ ↔ 2 / (μ * γ) < 2 := by
    rw [div_lt_iff₀ hprod]; constructor <;> intro h <;> linarith only [h]
  have s3 : μ * γ = 1 ↔ 2 / (μ * γ) = 2 := by
    rw [div_eq_iff hprod.ne']; constructor <;> intro h <;> linarith only [h]
  have t1 : (n : ℝ) - 2 + 2 / (μ * γ) < n ↔ 2 / (μ * γ) < 2 := by
    constructor <;> intro h <;> linarith only [h]
  have t2 : (n : ℝ) < (n : ℝ) - 2 + 2 / (μ * γ) ↔ 2 < 2 / (μ * γ) := by
    constructor <;> intro h <;> linarith only [h]
  have t3 : (n : ℝ) - 2 + 2 / (μ * γ) = n ↔ 2 / (μ * γ) = 2 := by
    constructor <;> intro h <;> linarith only [h]
  have u1 : 2 / ((n : ℝ) * μ) < γ ↔ 2 / (μ * γ) < n := by
    rw [div_lt_iff₀ (mul_pos hnpos hμ), div_lt_iff₀ hprod]
    constructor <;> intro h <;> linarith only [h]
  refine ⟨hpos1, hpos2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact r1.trans (s1.trans (t2.symm.trans A2.symm))
  · exact r3.trans (s3.trans (t3.symm.trans A3.symm))
  · exact r2.trans (s2.trans (t1.symm.trans A1.symm))
  · exact not_lt.symm.trans ((not_congr (u1.trans B1.symm)).trans not_lt)
  · exact u1.trans B1.symm
  · intro h3 h1
    have h2 : 2 / (μ * γ) = 2 := s3.mp h1
    have h3' : (3 : ℝ) ≤ n := by exact_mod_cast h3
    exact B1.mpr (by linarith only [h2, h3'])

end PaperFormalization.Internal

end
