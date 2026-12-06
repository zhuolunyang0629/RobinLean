module

public import PaperFormalization.Internal.GT836TraceChartStatement
public import PaperFormalization.Internal.GT836HalfBallTraceCore
public import PaperFormalization.Internal.WeakGradientBasic

/-! # V09b: partial-boundary zero trace (`gt836_half_ball_zero_trace_statement`)

For `ε = ±1`, the positive part `w = (εu)⁺` lies in `H¹` with trace `(ε Tr u)⁺ = 0` on `T*`; its zero
extension is `H¹` on `B₂`; contracting toward `-e_j`, cutting off and mollifying gives `C^∞`
approximants vanishing near `T*` that converge to `w` and its gradient in `L²(W*)`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev GT836TraceChart in
/-- V09b, exactly `gt836_half_ball_zero_trace_statement`. -/
theorem gt836_half_ball_zero_trace : GT836TraceChart.gt836_half_ball_zero_trace_statement := by
  dsimp only [GT836TraceChart.gt836_half_ball_zero_trace_statement]
  intro n hn j W hW hWb hWL u htr ε _
  obtain ⟨w, hwfst, hwtr⟩ := signed_positive_part hn j hW hWb hWL u htr ε
  obtain ⟨v, hv, hconv1, hconv2⟩ := zero_trace_approx hn j hW hWb hWL w hwtr
  refine ⟨w.val.snd, (has_weak_gradient_on_congr_ae hwfst Filter.EventuallyEq.rfl).mp w.property,
    (Lp.memLp w.val.fst).ae_eq hwfst, Lp.memLp w.val.snd, v, fun k => gradient (v k),
    fun k => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, s, hs, h4⟩ := hv k
    exact approximant_props j hW h1 h2 h3 hs h4
  · have heq (k : ℕ) : eLpNorm (fun x => v k x - max (ε * (u.val.fst : E n → ℝ) x) 0) 2
        (volume.restrict (W : Set (E n))) =
        eLpNorm (fun x => v k x - (w.val.fst : E n → ℝ) x) 2 (volume.restrict (W : Set (E n))) := by
      apply eLpNorm_congr_ae
      filter_upwards [hwfst] with x hx
      exact congrArg (fun a => v k x - a) hx.symm
    refine Tendsto.congr (fun k => (heq k).symm) ?_
    have hfin (k : ℕ) : eLpNorm (fun x => v k x - (w.val.fst : E n → ℝ) x) 2
        (volume.restrict (W : Set (E n))) ≠ ⊤ :=
      ((((hv k).2.1).restrict _).sub (Lp.memLp w.val.fst)).eLpNorm_ne_top
    refine (ENNReal.tendsto_toReal_iff hfin ENNReal.zero_ne_top).mp ?_
    rw [ENNReal.toReal_zero]
    exact hconv1
  · have hfin (k : ℕ) : eLpNorm (fun x => gradient (v k) x - (w.val.snd : E n → E n) x) 2
        (volume.restrict (W : Set (E n))) ≠ ⊤ :=
      ((((hv k).2.2.1).restrict _).sub (Lp.memLp w.val.snd)).eLpNorm_ne_top
    refine (ENNReal.tendsto_toReal_iff hfin ENNReal.zero_ne_top).mp ?_
    rw [ENNReal.toReal_zero]
    exact hconv2

end PaperFormalization.Internal

end
