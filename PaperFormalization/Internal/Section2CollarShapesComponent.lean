module

public import PaperFormalization.Internal.Section2CollarShapesLocal
import PaperFormalization.Internal.Section2CollarShapesSphere
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Collar shapes: boundary charts of a component

Every frontier point of a component of `B(0,R) \ closure B` lies on the frontier of `B` (where a local
exterior patch gives a chart) or on the sphere `‖x‖ = R` (where the cap chart applies). -/

set_option autoImplicit false

public section

open Set
open scoped NNReal

namespace PaperFormalization.Internal

/-- Boundary charts of a component of `B(0,R) \ closure B`. -/
theorem section2_collar_component_boundary {n : ℕ} {β : ℝ≥0} (hβn : β ≤ 1 ∨ n ≤ 1)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hBo : IsOpen B) {R₀ R : ℝ}
    (hR₀ : ∀ z ∈ closure B, ‖z‖ ≤ R₀) (hR : R₀ + 3 ≤ R) (hR0 : 0 < R)
    (Q₀ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (hloc : ∀ x ∈ frontier B, section2CollarPatchAt β B x) (p : EuclideanSpace ℝ (Fin n)) :
    ∀ z ∈ frontier (connectedComponentIn (Metric.ball 0 R \ closure B) p),
      section2CollarChartAt β (connectedComponentIn (Metric.ball 0 R \ closure B) p) z := by
  set U := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ closure B with hU_def
  set K := connectedComponentIn U p with hK_def
  have hUo : IsOpen U := Metric.isOpen_ball.sdiff isClosed_closure
  have hKo : IsOpen K := hUo.connectedComponentIn
  have hKU : K ⊆ U := connectedComponentIn_subset _ _
  have hKcB : Disjoint K (closure B) :=
    Set.disjoint_left.mpr fun w hw hwB => (hKU hw).2 hwB
  have habsorb : ∀ P ⊆ U, IsPreconnected P → ∀ w ∈ P, w ∈ K → P ⊆ K := by
    intro P hPU hP w hwP hwK
    rw [hK_def, connectedComponentIn_eq hwK]
    exact hP.subset_connectedComponentIn hwP hPU
  intro z hz
  have hzK : z ∉ K := by
    rw [hKo.frontier_eq] at hz
    exact hz.2
  have hzcl : z ∈ closure K := frontier_subset_closure hz
  have hzU : z ∉ U := by
    intro hzU
    obtain ⟨w, hwC, hwK⟩ := mem_closure_iff.mp hzcl _ hUo.connectedComponentIn
      (mem_connectedComponentIn hzU)
    exact hzK (habsorb _ (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn
      w hwC hwK (mem_connectedComponentIn hzU))
  by_cases hzcB : z ∈ closure B
  · have hzB : z ∉ B := by
      intro hzB
      have hd : Disjoint (closure K) B := (hKcB.mono_right subset_closure).closure_left hBo
      exact Set.disjoint_left.mp hd hzcl hzB
    have hzfr : z ∈ frontier B := ⟨hzcB, by rwa [hBo.interior_eq]⟩
    obtain ⟨ρ, hρ, W, -, hWc, hWsub, hWball, -, hWchart⟩ := hloc z hzfr
    obtain ⟨w, hwball, hwK⟩ := mem_closure_iff.mp hzcl _ Metric.isOpen_ball
      (Metric.mem_ball_self hρ)
    have hwW : w ∈ W := hWball w (fun h => Set.disjoint_left.mp hKcB hwK h) hwball
    have hWU : W ⊆ U := by
      intro v hv
      refine ⟨?_, (hWsub hv).1⟩
      have hvz := Metric.mem_ball.mp (hWsub hv).2
      have hz0 := hR₀ z hzcB
      rw [mem_ball_zero_iff]
      have := norm_le_norm_add_norm_sub' v z
      rw [← dist_eq_norm] at this
      linarith
    exact hWchart K (habsorb W hWU hWc.isPreconnected w hwW hwK) hKcB
  · have hzR : ‖z‖ = R := by
      have h1 : R ≤ ‖z‖ := not_lt.mp fun h => hzU ⟨mem_ball_zero_iff.mpr h, hzcB⟩
      have h2 : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
        (closure_mono (hKU.trans Set.sdiff_subset)).trans Metric.closure_ball_subset_closedBall hzcl
      rw [mem_closedBall_zero_iff] at h2
      linarith
    apply section2_collar_sphere_chart hβn hR0 hzR Q₀ one_pos
    intro w hw
    constructor
    · intro hwK
      exact mem_ball_zero_iff.mp (hKU hwK).1
    · intro hwR
      set V := Metric.ball z 1 ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R with hV_def
      have hVU : V ⊆ U := by
        intro v hv
        refine ⟨hv.2, fun hvB => ?_⟩
        have h1 := hR₀ v hvB
        have h2 := Metric.mem_ball.mp hv.1
        have h3 := norm_le_norm_add_norm_sub' z v
        rw [← dist_eq_norm, dist_comm] at h3
        linarith
      have hVc : IsPreconnected V := ((convex_ball z 1).inter (convex_ball 0 R)).isPreconnected
      obtain ⟨w', hw'ball, hw'K⟩ := mem_closure_iff.mp hzcl _ Metric.isOpen_ball
        (Metric.mem_ball_self one_pos)
      exact habsorb V hVU hVc w' ⟨hw'ball, (hKU hw'K).1⟩ hw'K
        ⟨Metric.mem_ball.mpr hw, mem_ball_zero_iff.mpr hwR⟩

end PaperFormalization.Internal

end
