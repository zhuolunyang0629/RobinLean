module

public import PaperFormalization.Internal.GT836DirichletMainConfig
public import PaperFormalization.Internal.GT836DirichletGraphHyp
public import PaperFormalization.Internal.GT836DirichletStatement
public import PaperFormalization.Internal.GT836NormalizedFrame

/-! # Outer Dirichlet `C^{1,β}` estimate (`gt836_outer_dirichlet`)

Final assembly of the anisotropic single-chart route: the frame `(j, K)` (frame normalisation), the chart scale
`s = r/(4(M+1))`, the ellipticity and coefficient constants `λ`, `K'` and the GT constant `C_GT`
(`step4_gt`) depend only on `(n, β, r, M)`; for each configuration, Step 1 (`step1_chart`) provides
`U = u ∘ Ψ`, the lift `Ê` and the zero-trace clause, and `main_config` concludes. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal

/-- The model half ball `B(0,2) ∩ {x_j > 0}` is open. -/
theorem GT836V11.main_halfBall_isOpen {n : ℕ} (j : Fin n) :
    IsOpen {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2 | 0 < x j} := by
  have hcj : Continuous fun z : EuclideanSpace ℝ (Fin n) => z j := PiLp.continuous_apply 2 _ j
  exact Metric.isOpen_ball.inter (isOpen_lt continuous_const hcj)

/-- The outer Dirichlet `C^{1,β}` estimate near a boundary point. -/
theorem gt836_outer_dirichlet : gt836_outer_dirichlet_statement := by
  intro hGT _E _O n hn β hβ0 hβ1 r M hr hM
  have hcs := GT836V11.main_consts hr hM
  have hfr := gt836_frame n hn
  have hlam := GT836V11.main_lam_pos n hcs.1 hM
  have hK' := GT836V11.main_K'_pos hn β hcs.1 hM
  refine ⟨_, GT836V11.main_Cfin_pos (n := n) (GT836V11.main_c1_nonneg β hcs.1 hM)
    (GT836V11.step4_gt hGT n hn hfr.choose β hβ0 hβ1 _ _ hlam hK').choose_spec.1.le
    (GT836V11.main_dataConst_nonneg n β hcs.1 hM), ?_⟩
  intro W hWb hWL a _ha Q b hb0 hbC hN hgraph u F hF _NF hNF _G htr hweak _S
  have hgh := GT836V11.graph_hyps b β hM hb0 hbC hN
  have h1 := GT836V11.step1_chart hn hfr.choose hfr.choose_spec.choose
    hfr.choose_spec.choose_spec.1 W ⟨_, GT836V11.main_halfBall_isOpen hfr.choose⟩ rfl hWb hWL
    a Q b hcs.1 hM hcs.2.1 hbC hgh.1 hgh.2.1 hgraph u F hF htr
  have h2 := h1.choose_spec.2.2
  have h3 := h2.choose_spec.2.2.2.2
  exact GT836V11.main_config hGT hn hfr.choose hfr.choose_spec.choose
    hfr.choose_spec.choose_spec.1 β hβ0 hβ1 _ _ hlam hK' W
    ⟨_, GT836V11.main_halfBall_isOpen hfr.choose⟩ rfl a Q b hcs.1 hM hcs.2.1 hcs.2.2.1
    hcs.2.2.2 hbC hgh.1 hgh.2.1 hgh.2.2 rfl rfl hgraph u F hF hNF hweak h1.choose h3.choose
    h1.choose_spec.1 h1.choose_spec.2.1 h2.choose h2.choose_spec.1 h2.choose_spec.2.2.1
    h2.choose_spec.2.2.2.1 h3.choose_spec.1 h3.choose_spec.2.1 h3.choose_spec.2.2

end PaperFormalization.Internal

end
