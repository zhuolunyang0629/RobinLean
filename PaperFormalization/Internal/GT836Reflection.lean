module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperFormalization.Internal.GT836ReflectionH1
public import PaperFormalization.Internal.GT836ReflectionWeakForm
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import PaperFormalization.Internal.WeakGradientBasic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # GT 8.36 flat-boundary reflection: the exact extension theorem -/

set_option autoImplicit false

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff BigOperators

namespace PaperFormalization.Internal

/-- Even H¹ reflection and the crossing-interface weak equation on a flat half-ball. -/
theorem gt836_reflection_weak_equation :
  ∀ (n : ℕ) (j : Fin n) (r : ℝ), 0 < r →
  let E := EuclideanSpace ℝ (Fin n)
  let B : TopologicalSpace.Opens E := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  let R : E → E := fun x => WithLp.toLp 2 (fun i => if i = j then -x i else x i)
  let fold : E → E := fun x => if 0 ≤ x j then x else R x
  let sign : E → Fin n → ℝ := fun x i => if x j < 0 ∧ i = j then -1 else 1
  ∀ W : TopologicalSpace.Opens E,
  (W : Set E) = {x ∈ (B : Set E) | 0 < x j} →
  ∀ (u : E → ℝ) (Du : E → E) (A : Fin n → Fin n → E → ℝ)
    (F : Fin n → E → ℝ) (g : E → ℝ),
  Sobolev.has_weak_gradient_on W u Du →
  MemLp u 2 (volume.restrict (W : Set E)) →
  MemLp Du 2 (volume.restrict (W : Set E)) →
  (∀ i k, MemLp (A i k) ∞ (volume.restrict (W : Set E))) →
  (∀ i, MemLp (F i) 2 (volume.restrict (W : Set E))) →
  MemLp g 2 (volume.restrict (W : Set E)) →
  (∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ (B : Set E) →
    (∫ x, (∑ i, ∑ k, A i k x * Du x k *
      (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ))) ∂volume.restrict (W : Set E)) =
    ∫ x, (∑ i, F i x * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ))) - g x * ψ x
      ∂volume.restrict (W : Set E)) →
  let ue : E → ℝ := fun x => u (fold x)
  let De : E → E := fun x => WithLp.toLp 2 (fun i => sign x i * Du (fold x) i)
  let Ae := fun i k x => sign x i * sign x k * A i k (fold x)
  let Fe := fun i x => sign x i * F i (fold x)
  Sobolev.has_weak_gradient_on B ue De ∧
  MemLp ue 2 (volume.restrict (B : Set E)) ∧
  MemLp De 2 (volume.restrict (B : Set E)) ∧
  ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ (B : Set E) →
    (∫ x, (∑ i, ∑ k, Ae i k x * De x k *
      (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ))) ∂volume.restrict (B : Set E)) =
    ∫ x, (∑ i, Fe i x * (fderiv ℝ ψ x) (PiLp.single 2 i (1 : ℝ))) -
      g (fold x) * ψ x ∂volume.restrict (B : Set E)
 := by
  intro n j r _hr
  dsimp only
  intro W hW u Du A F g hw hu hD hA hF hg heq
  have hR (x : EuclideanSpace ℝ (Fin n)) :
      WithLp.toLp 2 (fun i => if i = j then -x i else x i) =
        gt836ReflectionIsometry j x := by
    ext i
    simp only [gt836ReflectionIsometry_apply]
  simp only [hR]
  change Sobolev.has_weak_gradient_on
      ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
      (fun x => u (gt836ReflectionFold j x)) (gt836ReflectionGradient j Du) ∧
    MemLp (fun x => u (gt836ReflectionFold j x)) 2
      (volume.restrict (Metric.ball 0 r)) ∧
    MemLp (gt836ReflectionGradient j Du) 2 (volume.restrict (Metric.ball 0 r)) ∧ _
  refine ⟨gt836Reflection_has_weak_gradient j r W hW hw hu hD,
    gt836Reflection_memLp_fold j r (hW ▸ hu),
    gt836Reflection_memLp_gradient j r (hW ▸ hD), ?_⟩
  exact gt836Reflection_crossing_equation j r Du A F g
    (hW ▸ hD) (fun i k => hW ▸ hA i k) (fun i => hW ▸ hF i) (hW ▸ hg)
    (by simpa only [hW, TopologicalSpace.Opens.coe_mk] using heq)

end PaperFormalization.Internal
