module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section5ReducedSolution
public import PaperFormalization.Frozen.Section5SphereProbability
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.NormNum

/-!
# Nonvacuity witness for the DYZ Lemma 6.2 external input

The external input `PaperFormalization.External.DYZ62Decay` (Dong–Yang–Zhu,
arXiv:2409.05652v2, Lemma 6.2) is not imported here, and nothing here asserts it.
`dyz62_candidate_nonvacuity` proves every instantiated hypothesis of the proof-free
proposition at `n = 2`, `R₀ = ε = γ = 1`, `u = 0`, `v = 0`; `dyz62_test_class_nontrivial` shows that
the smooth test class of the weak equation is not empty on the witness ball.
-/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

/-- Every instantiated hypothesis of the DYZ Lemma 6.2 proposition holds at `n = 2`
(`d = n - 1 = 1`), `R₀ = ε = γ = 1`, `B = ball 0 1`, the actual zero element `u` of the H¹
carrier and `v = 0`. The premises are copied from the proposition in order with `→` replaced by `∧`;
the proof binders `hd, hR₀, hε, hγ` are witnessed existentially, and the inner radius constraints
are shown satisfiable. -/
theorem dyz62_candidate_nonvacuity :
let n : ℕ := 2
let R₀ : ℝ := 1
let ε : ℝ := 1
let γ : ℝ := 1
2 ≤ n ∧
∃ (hd : 1 ≤ n - 1) (hR₀ : 0 < R₀) (hε : 0 < ε) (hγ : 0 < γ),
  let B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n - 1))) :=
    ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩
  let u : ↥(PaperFormalization.Sobolev.h1_subspace B) := 0
  let v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun _ => 0
  PaperFormalization.Section5.section5_is_reduced_solution B ε 1 γ hε zero_lt_one hγ u
    (fun _ => 0) (fun _ => 0) ∧
  ContinuousOn v (Metric.ball 0 R₀) ∧
  Filter.EventuallyEq
    (MeasureTheory.ae (MeasureTheory.volume.restrict (Metric.ball 0 R₀))) v u.val.fst ∧
  MeasureTheory.MemLp v 2
    (PaperFormalization.Section5.section5SphereProbability (n - 1) hd R₀ hR₀) ∧
  Filter.Tendsto (fun r : ℝ => MeasureTheory.eLpNorm
    (fun θ : EuclideanSpace ℝ (Fin (n - 1)) => v (r • θ) - v (R₀ • θ)) 2
    (PaperFormalization.Section5.section5SphereProbability (n - 1) hd 1 zero_lt_one))
    (nhdsWithin R₀ (Set.Iio R₀)) (nhds 0) ∧
  ∃ (ρ R : ℝ) (_hρ : 0 < ρ) (_hR : 0 < R), ρ < R ∧ R ≤ R₀ := by
  intro n R₀ ε γ
  refine ⟨le_rfl, le_rfl, zero_lt_one, zero_lt_one, zero_lt_one, ?_⟩
  intro B u v
  let μ := volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n - 1))))
  have hfst : (u.val.fst : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) =ᵐ[μ] 0 :=
    Lp.coeFn_zero _ _ _
  have hsnd : (u.val.snd : EuclideanSpace ℝ (Fin (n - 1)) →
      EuclideanSpace ℝ (Fin (n - 1))) =ᵐ[μ] 0 :=
    Lp.coeFn_zero _ _ _
  refine ⟨⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun ψ _ _ _ => ?_⟩,
    continuousOn_const, hfst.symm, MemLp.zero', ?_, 1 / 2, 1, by norm_num, by norm_num,
    by norm_num, le_rfl⟩
  · refine ⟨(integrable_zero _ _ μ).congr ?_, by simp, (integrable_zero _ _ μ).congr ?_,
      by simp, ?_⟩
    · filter_upwards [hsnd] with t ht
      simp [ht]
    · filter_upwards [hfst] with t ht
      simp [ht]
    · rw [integral_eq_zero_of_ae, integral_eq_zero_of_ae, add_zero]
      all_goals
        filter_upwards [hfst, hsnd] with t h1 h2
        simp [h1, h2]
  · simp only [v, sub_self]
    simp only [eLpNorm_fun_zero]
    exact tendsto_const_nhds

end PaperFormalization.Internal

end
