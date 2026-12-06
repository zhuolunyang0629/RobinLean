module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.ByContra

/-! # The first-mode projection part 2: the scalar `A, B` bounds inequalities

With `e = ε + r²`, `|A| ≤ Cr/c²`, `|a|, |f| ≤ C r e`, `|G̃| ≤ C e + C P` (`P = r^{1+β}`):
`|((N−2)/r + 2r/e) A + ((a − f)/r)/(c² e) + G̃/(c² e)| ≤ K C + K C P/e`, `K = (N+4)/c²`. -/

set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

theorem section7_proj_H_bound (N r ε c2 C P A a f Gt : ℝ) (hN : 2 ≤ N) (hr : 0 < r) (hε : 0 < ε)
    (hc2 : 0 < c2) (hC : 0 ≤ C) (hP : 0 ≤ P) (hA : |A| ≤ C * r / c2)
    (ha : |a| ≤ C * r * (ε + r ^ 2)) (hf : |f| ≤ C * r * (ε + r ^ 2))
    (hG : |Gt| ≤ C * (ε + r ^ 2) + C * P) :
    |((N - 2) / r + 2 * r / (ε + r ^ 2)) * A + ((a - f) / r) / (c2 * (ε + r ^ 2)) +
        Gt / (c2 * (ε + r ^ 2))| ≤
      (N + 4) / c2 * C + (N + 4) / c2 * C * P / (ε + r ^ 2) := by
  have he : 0 < ε + r ^ 2 := by positivity
  set e := ε + r ^ 2 with he_def
  have hcoef : 0 ≤ (N - 2) / r + 2 * r / e := by
    have h1 : 0 ≤ (N - 2) / r := div_nonneg (by linarith) hr.le
    have h2 : 0 ≤ 2 * r / e := div_nonneg (by linarith) he.le
    linarith
  have hX : 0 ≤ C / c2 := div_nonneg hC hc2.le
  have hre : r ^ 2 / e ≤ 1 := by
    rw [div_le_one he]
    linarith
  have hT1 : |((N - 2) / r + 2 * r / e) * A| ≤ N * (C / c2) := by
    rw [abs_mul, abs_of_nonneg hcoef]
    calc ((N - 2) / r + 2 * r / e) * |A| ≤ ((N - 2) / r + 2 * r / e) * (C * r / c2) :=
          mul_le_mul_of_nonneg_left hA hcoef
      _ = (N - 2) * (C / c2) + 2 * (C / c2) * (r ^ 2 / e) := by
          field_simp
      _ ≤ (N - 2) * (C / c2) + 2 * (C / c2) * 1 := by
          have := mul_le_mul_of_nonneg_left hre (by linarith : (0 : ℝ) ≤ 2 * (C / c2))
          linarith
      _ = N * (C / c2) := by ring
  have haf : |a - f| ≤ 2 * (C * r * e) := by
    have h1 := abs_le.mp ha
    have h2 := abs_le.mp hf
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hT2 : |((a - f) / r) / (c2 * e)| ≤ 2 * (C / c2) := by
    rw [abs_div, abs_div, abs_of_pos hr, abs_of_pos (mul_pos hc2 he), div_div,
      div_le_iff₀ (by positivity)]
    calc |a - f| ≤ 2 * (C * r * e) := haf
      _ = 2 * (C / c2) * (r * (c2 * e)) := by
          field_simp
  have hT3 : |Gt / (c2 * e)| ≤ C / c2 + C / c2 * (P / e) := by
    rw [abs_div, abs_of_pos (mul_pos hc2 he), div_le_iff₀ (by positivity)]
    calc |Gt| ≤ C * e + C * P := hG
      _ = (C / c2 + C / c2 * (P / e)) * (c2 * e) := by
          field_simp
  have hZ : 0 ≤ C / c2 * (P / e) := mul_nonneg hX (div_nonneg hP he.le)
  have htri : |((N - 2) / r + 2 * r / e) * A + ((a - f) / r) / (c2 * e) + Gt / (c2 * e)| ≤
      |((N - 2) / r + 2 * r / e) * A| + |((a - f) / r) / (c2 * e)| + |Gt / (c2 * e)| := by
    have h1 := abs_add_le (((N - 2) / r + 2 * r / e) * A + ((a - f) / r) / (c2 * e)) (Gt / (c2 * e))
    have h2 := abs_add_le (((N - 2) / r + 2 * r / e) * A) (((a - f) / r) / (c2 * e))
    linarith
  have hfin : (N + 4) / c2 * C + (N + 4) / c2 * C * P / e =
      (N + 4) * (C / c2) + (N + 4) * (C / c2 * (P / e)) := by
    field_simp
  rw [hfin]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ N + 3) hZ]

end PaperFormalization.Internal

end
