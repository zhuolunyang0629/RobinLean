module

public import PaperFormalization.Internal.Section5UHStatementsA3B
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4

namespace PaperFormalization.Internal

/-! Boundary bridges for Lemma 5.5 (Appendix A of the paper): C²,σ and C¹,¹ boundaries give C¹,β boundaries; essential supremum of a boundary representative is dominated by the pointwise supremum. -/

theorem section5_memHolder_of_lipschitzOn_ball {m : ℕ} (r : ℝ) (β : ℝ≥0) (hβ : β ≤ 1)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (K : ℝ≥0)
    (hg : LipschitzOnWith K g (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r)) :
    MemHolder β (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r => g y) := by
  have h1 : HolderWith K 1 (fun y : Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r => g y) := by
    intro x y
    have := hg x.2 y.2
    simpa [Subtype.edist_eq] using this
  have : BoundedSpace (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) :=
    boundedSpace_val_set_iff.2 Metric.isBounded_ball
  exact MemHolder.of_le ⟨K, h1⟩ hβ

theorem section5_c11_c1beta_boundary : section5_c11_c1beta_boundary_statement := by
  intro n β hβ Ω hΩ x hx
  obtain ⟨r, hr, Q, φ, h0, hC1, K, hK, hiff⟩ := hΩ x hx
  exact ⟨r, hr, Q, φ, h0, hC1, section5_memHolder_of_lipschitzOn_ball r β hβ _ K hK, hiff⟩

theorem section5_sup_bound_of_lt_top {d : ℕ} {F : Type*} [SeminormedAddCommGroup F]
    (S : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → F)
    (h : section3SupNorm S f < ⊤) : ∃ K : ℝ≥0, ∀ x ∈ S, ‖f x‖₊ ≤ K := by
  refine ⟨(section3SupNorm S f).toNNReal, fun x hx => ?_⟩
  have : ENNReal.ofReal ‖f x‖ ≤ section3SupNorm S f :=
    le_iSup (fun x : S => ENNReal.ofReal ‖f x‖) ⟨x, hx⟩
  refine ENNReal.le_toNNReal_of_coe_le ?_ h.ne
  rw [ofReal_norm] at this
  exact this

theorem section5_c2sigma_chart_c1beta_boundary : section5_c2sigma_chart_c1beta_boundary_statement := by
  intro n σ β hβ B hch x hx
  obtain ⟨r, hr, Qx, q, h0, hnorm, hiff⟩ := hch x hx
  have hsup : section3SupNorm (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r)
      (fderiv ℝ (fderiv ℝ q.val)) < ⊤ := by
    unfold section4C2HolderNorm at hnorm
    exact (ENNReal.add_lt_top.1 (ENNReal.add_lt_top.1 hnorm).1).2
  obtain ⟨K, hK⟩ := section5_sup_bound_of_lt_top _ _ hsup
  have hd : DifferentiableOn ℝ (fderiv ℝ q.val) (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r) :=
    (q.2.fderiv_of_isOpen (m := 1) Metric.isOpen_ball (by norm_num)).differentiableOn one_ne_zero
  have hL : LipschitzOnWith K (fderiv ℝ q.val) (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => hd.differentiableAt (Metric.isOpen_ball.mem_nhds hy)) hK (convex_ball _ _)
  exact ⟨r, hr, Qx, q.val, h0, q.2.of_le (by norm_num),
    section5_memHolder_of_lipschitzOn_ball r β hβ _ K hL, hiff⟩

theorem section5_ess_sup_le_sup : section5_ess_sup_le_sup_statement := by
  intro n Ω SΩ φ f hf
  rw [← eLpNorm_congr_ae hf, eLpNorm_exponent_top, eLpNormEssSup]
  refine essSup_le_of_ae_le _ ?_
  refine ae_restrict_of_forall_mem isClosed_frontier.measurableSet ?_
  intro x hx
  refine le_trans (le_of_eq (ofReal_norm (f x)).symm) ?_
  exact le_iSup (fun x : (frontier (Ω : Set (EuclideanSpace ℝ (Fin n)))) =>
    ENNReal.ofReal ‖f x‖) ⟨x, hx⟩
  all_goals exact (Lp.aestronglyMeasurable φ).congr hf.symm


end PaperFormalization.Internal

end
