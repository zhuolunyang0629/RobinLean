module

public import PaperFormalization.Internal.Section3AffineBridgeC1Statement
public import PaperFormalization.Internal.Section3AffineBridgeC1Robin
public import PaperFormalization.Internal.Section5AffineBridgeH1
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# C¹ port of the Section 5 affine local bridge
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal Interval
open PaperFormalization
open PaperFormalization.Section3

namespace PaperFormalization.Internal

section Main

theorem section3AffineBridgeC1_main {n : ℕ} (hn : 2 ≤ n) {ε γ R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hR : 0 < R) (hc₁ : 0 < c₁)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hgeom : section3_graph_geometry R c₁ c₂ h)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) =
      section3GapSet Set.univ a Q ε R h 0 R)
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (u : ↥(Sobolev.h1_subspace W))
    (hu : section3_is_local_robin_solution n hn W hb hl a Q ε R γ h g u)
    (A bn : ℝ) (b : EuclideanSpace ℝ (Fin (n - 1))) :
    ∃ (w : ↥(Sobolev.h1_subspace W))
      (gNew : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
      (∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
        w.val.fst x = u.val.fst x -
          (A + inner ℝ b (Q (x - a)).fst + bn * (Q (x - a)).snd)) ∧
      (∀ i : Fin 2, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        gNew i t = g i t - A - inner ℝ b t -
          bn * ((if i = 0 then ε / 2 else -ε / 2) + (h i) t) -
          γ * ((if i = 0 then -inner ℝ b (gradient (h i) t) + bn
            else inner ℝ b (gradient (h i) t) - bn) /
            Real.sqrt (1 + ‖fderiv ℝ (h i) t‖ ^ 2))) ∧
      section3_is_local_robin_solution n hn W hb hl a Q ε R γ h gNew w := by
  classical
  refine (⟨_, rfl⟩ : ∃ T : ↥(Sobolev.h1_subspace W) →L[ℝ] Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))),
      T = Section2.boundary_trace n hn W hb hl).elim fun T hT => ?_
  refine (section5AffineBridge_affine_h1 hn W hb hl T hT
    (Q.symm (WithLp.toLp 2 (b, bn))) a A).elim fun v₀ hv => ?_
  have hv₁ := hv.1
  have hv₂ := hv.2.1
  have hv₃ := hv.2.2
  refine ⟨u - v₀, fun i t => g i t - A - inner ℝ b t -
    bn * ((if i = 0 then ε / 2 else -ε / 2) + (h i) t) -
    γ * section5AffineBridgeNormal b bn h i t, ?_, fun i t _ => rfl, ?_⟩
  · filter_upwards [section5AffineBridge_h1_fst_sub W u v₀, hv₁] with x hx1 hx2
    rw [hx1, hx2, section5AffineBridge_inner_chart Q b bn (x - a)]
    ring
  · refine section3AffineBridgeC1_robin hn hε hγ hR hc₁ h hgeom a Q W hb hl hW g u hu T hT A bn b
      (u - v₀) ?_ ?_
    · filter_upwards [section5AffineBridge_h1_snd_sub W u v₀, hv₂] with x hx1 hx2
      rw [hx1, hx2]
    · exact section5AffineBridge_trace_sub_affine T u v₀ _ _ hv₃ Filter.EventuallyEq.rfl


end Main

/-- Subtracting an affine function of the chart coordinates from a local Robin solution
gives a local Robin solution with explicitly shifted data (graphs only C¹). -/
theorem section3_affine_bridge : section3_affine_bridge_statement := by
  intro n hn ε γ R c₁ c₂ hε hγ hR hc₁ hc₂ h hgeom a Q W hb hl hW g u hu A bn b
  exact section3AffineBridgeC1_main hn hε hγ hR hc₁ h hgeom a Q W hb hl hW g u hu A bn b

end PaperFormalization.Internal
