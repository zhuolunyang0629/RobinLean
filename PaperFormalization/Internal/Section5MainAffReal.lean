module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- `a ↦ √(1 + a²)` is 1-Lipschitz. -/
theorem section5_aff_sqrt_sub_le (a b : ℝ) :
    |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| ≤ |a - b| := by
  have hx : 1 ≤ Real.sqrt (1 + a ^ 2) := by
    rw [Real.one_le_sqrt]; nlinarith only [sq_nonneg a]
  have hy : 1 ≤ Real.sqrt (1 + b ^ 2) := by
    rw [Real.one_le_sqrt]; nlinarith only [sq_nonneg b]
  have ha : |a| ≤ Real.sqrt (1 + a ^ 2) := Real.abs_le_sqrt (by nlinarith only [sq_nonneg a])
  have hb : |b| ≤ Real.sqrt (1 + b ^ 2) := Real.abs_le_sqrt (by nlinarith only [sq_nonneg b])
  set x := Real.sqrt (1 + a ^ 2) with hxdef
  set y := Real.sqrt (1 + b ^ 2) with hydef
  have hx2 : x ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by nlinarith only [sq_nonneg a])
  have hy2 : y ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by nlinarith only [sq_nonneg b])
  have hprod : (x - y) * (x + y) = (a - b) * (a + b) := by nlinarith only [hx2, hy2]
  have hpos : 0 < x + y := by linarith only [hx, hy]
  have hab : |a + b| ≤ x + y := (abs_add_le a b).trans (add_le_add ha hb)
  have h1 : |x - y| * (x + y) = |a - b| * |a + b| := by
    have := congrArg abs hprod
    rw [abs_mul, abs_mul, abs_of_pos hpos] at this
    exact this
  have h2 : |x - y| * (x + y) ≤ |a - b| * (x + y) := by
    rw [h1]; exact mul_le_mul_of_nonneg_left hab (abs_nonneg _)
  exact le_of_mul_le_mul_right h2 hpos

/-- Difference estimate for a quotient by `√(1 + a²)`. -/
theorem section5_aff_div_sqrt_sub_le (ν ν' a a' Ln Nb M d : ℝ) (hd : 0 ≤ d) (hNb : 0 ≤ Nb)
    (hν : |ν - ν'| ≤ Ln * d) (hν' : |ν'| ≤ Nb) (ha : |a - a'| ≤ M * d) :
    |ν / Real.sqrt (1 + a ^ 2) - ν' / Real.sqrt (1 + a' ^ 2)| ≤ (Ln + Nb * M) * d := by
  have hx : 1 ≤ Real.sqrt (1 + a ^ 2) := by
    rw [Real.one_le_sqrt]; nlinarith only [sq_nonneg a]
  have hy : 1 ≤ Real.sqrt (1 + a' ^ 2) := by
    rw [Real.one_le_sqrt]; nlinarith only [sq_nonneg a']
  set x := Real.sqrt (1 + a ^ 2) with hxdef
  set y := Real.sqrt (1 + a' ^ 2) with hydef
  have hxy : |x - y| ≤ M * d := (section5_aff_sqrt_sub_le a a').trans ha
  have hxpos : 0 < x := by linarith only [hx]
  have hypos : 0 < y := by linarith only [hy]
  have e : ν / x - ν' / y = (ν - ν') / x + ν' * ((y - x) / (x * y)) := by
    field_simp
    ring
  rw [e]
  have t1 : |(ν - ν') / x| ≤ Ln * d := by
    rw [abs_div, abs_of_pos hxpos]
    calc |ν - ν'| / x ≤ |ν - ν'| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) one_pos hx
      _ ≤ Ln * d := by rw [div_one]; exact hν
  have t2 : |ν' * ((y - x) / (x * y))| ≤ Nb * (M * d) := by
    rw [abs_mul]
    have hq : |(y - x) / (x * y)| ≤ M * d := by
      rw [abs_div, abs_of_pos (mul_pos hxpos hypos)]
      calc |y - x| / (x * y) ≤ |y - x| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) one_pos (by nlinarith only [hx, hy])
        _ ≤ M * d := by rw [div_one, abs_sub_comm]; exact hxy
    exact mul_le_mul hν' hq (abs_nonneg _) hNb
  calc _ ≤ |(ν - ν') / x| + |ν' * ((y - x) / (x * y))| := abs_add_le _ _
    _ ≤ Ln * d + Nb * (M * d) := add_le_add t1 t2
    _ = (Ln + Nb * M) * d := by ring

end PaperFormalization.Internal

end
