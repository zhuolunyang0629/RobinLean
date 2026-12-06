module

public import PaperFormalization.Internal.GT836DirichletChart
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Outer Dirichlet estimate, graph hypotheses in usable form

From the outer Dirichlet hypotheses on `b` (`b 0 = 0`, `C¹` on `B(0,r)`, `sup |b| + sup ‖Db‖ + [Db]_β ≤ M`): `b` is
`M`-Lipschitz on `B(0,r)`, `|b y| ≤ M ‖y‖`, and `[Db]_β ≤ M` (the inputs `hbL`, `hbabs`, `hHol` of the chart lemmas). -/

set_option autoImplicit false

public section

open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal.GT836V11

/-- The outer Dirichlet graph hypotheses in usable form: from `b 0 = 0`, `b ∈ C¹(B(0,r))` and
`sup |b| + sup ‖Db‖ + [Db]_β ≤ M` on `B(0, r)`: `b` is `M`-Lipschitz, `|b y| ≤ M ‖y‖`, `[Db]_β ≤ M`. -/
theorem graph_hyps {m : ℕ} (b : E m → ℝ) {r M : ℝ} (β : ℝ≥0) (hM : 0 < M) (hb0 : b 0 = 0)
    (hbC : ContDiffOn ℝ 1 b (Metric.ball 0 r))
    (hN : Section3.section3SupNorm (Metric.ball 0 r) b +
      Section3.section3SupNorm (Metric.ball 0 r) (fderiv ℝ b) +
      Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M) :
    LipschitzOnWith (Real.toNNReal M) b (Metric.ball 0 r) ∧
    (∀ y ∈ Metric.ball (0 : E m) r, |b y| ≤ M * ‖y‖) ∧
    Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M := by
  have hdiff : ∀ y ∈ Metric.ball (0 : E m) r, DifferentiableAt ℝ b y := fun y hy =>
    (hbC.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt one_ne_zero
  have hsup : Section3.section3SupNorm (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M :=
    (le_add_right (le_add_left le_rfl)).trans hN
  have hDb : ∀ y ∈ Metric.ball (0 : E m) r, ‖fderiv ℝ b y‖ ≤ M := fun y hy => by
    have h1 : ENNReal.ofReal ‖fderiv ℝ b y‖ ≤ ENNReal.ofReal M :=
      (le_iSup (fun x : (Metric.ball (0 : E m) r) => ENNReal.ofReal ‖fderiv ℝ b x‖) ⟨y, hy⟩).trans
        hsup
    exact (ENNReal.ofReal_le_ofReal_iff hM.le).1 h1
  refine ⟨(convex_ball (0 : E m) r).lipschitzOnWith_of_nnnorm_fderiv_le hdiff fun y hy => ?_,
    fun y hy => graph_abs_le hb0 hdiff hDb hy, (le_add_left le_rfl).trans hN⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hM.le]
  exact hDb y hy

end PaperFormalization.Internal.GT836V11

end
