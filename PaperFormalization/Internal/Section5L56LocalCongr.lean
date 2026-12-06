module

public import PaperFormalization.Internal.Section5L56Statements2
public import PaperFormalization.Frozen.Section3LocalRobinSolution
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-! # Lemma 5.6: congruence of the local Robin predicate in the face datum

`section5_l56_local_robin_congr` proves `section5_l56_local_robin_congr_statement` :
`section3_is_local_robin_solution` uses the datum `g` only through
`g i (Q (x - a)).fst` against the face measures, which live on the open set `{‖(Q (x - a)).fst‖ < R}`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

/-- Congruence of the local Robin predicate in the face datum. -/
theorem section5_l56_local_robin_congr : section5_l56_local_robin_congr_statement := by
  intro n hn W hb hl a Q ε R γ h g g' u hgg' hsol
  unfold Section3.section3_is_local_robin_solution at hsol ⊢
  intro T fm ψ hψ hψR
  have hs := hsol ψ hψ hψR
  obtain ⟨h1, h2, h3⟩ := hs
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) => ‖(Q (x - a)).fst‖) :=
    ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).continuous.comp
      (Q.continuous.comp (continuous_id.sub continuous_const))).norm
  have hO : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ‖(Q (x - a)).fst‖ < R} :=
    (isOpen_lt hcont continuous_const).measurableSet
  have hae : ∀ i : Fin 2, (fun x => (T u x - g i (Q (x - a)).fst) * ψ x) =ᵐ[fm i]
      (fun x => (T u x - g' i (Q (x - a)).fst) * ψ x) := by
    intro i
    have hsub : Section3.section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))) ⊆
        {x : EuclideanSpace ℝ (Fin n) | ‖(Q (x - a)).fst‖ < R} := fun x hx => hx.1.1
    have hmem : ∀ᵐ x ∂(fm i), x ∈ {x : EuclideanSpace ℝ (Fin n) | ‖(Q (x - a)).fst‖ < R} :=
      (ae_restrict_mem hO).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    filter_upwards [hmem] with x hx
    have hx' : (Q (x - a)).fst ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R :=
      mem_ball_zero_iff.2 hx
    rw [hgg' i _ hx']
  refine ⟨h1, fun i => (h2 i).congr (hae i), ?_⟩
  have hsum : (∑ i : Fin 2, γ⁻¹ * ∫ x, (T u x - g' i (Q (x - a)).fst) * ψ x ∂fm i) =
      ∑ i : Fin 2, γ⁻¹ * ∫ x, (T u x - g i (Q (x - a)).fst) * ψ x ∂fm i :=
    Finset.sum_congr rfl fun i _ => by rw [integral_congr_ae (hae i)]
  rw [hsum]
  exact h3

end PaperFormalization.Internal

end
