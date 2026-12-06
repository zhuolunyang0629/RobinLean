module

public import PaperFormalization.Internal.Section5L56Statements4
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

/-! # Lemma 5.6: ENNReal absorption of an `O(|t|²)` correction

`section5_l56_tilde_forcing_arith` proves `section5_l56_tilde_forcing_arith_statement`. The estimate is monotone in every ENNReal factor, so it holds also
when the essential supremum `Ed` is `⊤`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- ENNReal absorption of an `O(|t|²)` correction. -/
theorem section5_l56_tilde_forcing_arith : section5_l56_tilde_forcing_arith_statement := by
  intro C₄ C₆ C ε bt Gone X tn Ed hC₄ hC₆ _hε _htn hC hGone hX
  have hC4C : ENNReal.ofReal C₄ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by linarith)
  have hC6C : ENNReal.ofReal C₆ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by linarith)
  have h1 : ENNReal.ofReal |Gone + X| ≤ ENNReal.ofReal |Gone| + ENNReal.ofReal |X| :=
    (ENNReal.ofReal_le_ofReal (abs_add_le Gone X)).trans ENNReal.ofReal_add_le
  have h2 : ENNReal.ofReal |X| ≤ ENNReal.ofReal C₆ * ENNReal.ofReal (tn ^ 2) := by
    rw [← ENNReal.ofReal_mul hC₆]
    exact ENNReal.ofReal_le_ofReal hX
  calc ENNReal.ofReal |Gone + X| ≤ ENNReal.ofReal |Gone| + ENNReal.ofReal |X| := h1
    _ ≤ ENNReal.ofReal C₄ * (ENNReal.ofReal ε * Ed + ENNReal.ofReal (tn ^ 2 * |bt|)) +
        ENNReal.ofReal C₆ * ENNReal.ofReal (tn ^ 2) := add_le_add hGone h2
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal ε * Ed + ENNReal.ofReal (tn ^ 2 * |bt|)) +
        ENNReal.ofReal C * ENNReal.ofReal (tn ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_right hC4C zero_le)
        (mul_le_mul_of_nonneg_right hC6C zero_le)
    _ = ENNReal.ofReal C *
        (ENNReal.ofReal ε * Ed + ENNReal.ofReal (tn ^ 2 * |bt|) + ENNReal.ofReal (tn ^ 2)) :=
      (mul_add _ _ _).symm

end PaperFormalization.Internal

end
