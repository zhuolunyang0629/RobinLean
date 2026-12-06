module

public import PaperFormalization.Internal.Section8StepWSOdd
public import PaperFormalization.Internal.Section8StepWSOddPoint
public import PaperFormalization.Internal.Section8StepWSExtra

/-! # STEPW-S (Section 8): proof of the oddness sub-contract

`section8_stepws_oddness : s8_stepws_oddness_statement` with `Co = (1 + M₀ + 2M₁)/(1 − 2s)`: the
pointwise bound `section8_odd_point` holds on every fibre, hence for the fibre average. -/

set_option autoImplicit false

public section

open MeasureTheory Set Metric
open scoped NNReal
open PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

theorem section8_stepws_oddness : s8_stepws_oddness_statement := by
  intro n hn R₀ c₁ σ M hR₀ hσ hσ1 hc₁ hM K s hK hs0 hs
  have hM0 := hM 0
  have hM1 := hM 1
  have hs2 : 0 < 1 - 2 * s := by linarith
  refine ⟨(1 + M 0 + 2 * M 1) / (1 - 2 * s), by positivity, ?_⟩
  intro ε hε _hεR h hgeom hnorm a Q W hW V hV _hVbd hgrad j _hhj hVodd t ht
  refine section8_fibre_avg_le hε _ ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun z hz => ?_)
  exact section8_odd_point hn σ M hR₀ hc₁ hε hK hs0 hs hM h hgeom hnorm a Q W hW V hV hgrad j hVodd t
    (mem_ball_zero_iff.1 ht) z hz

end PaperFormalization.Internal

end
