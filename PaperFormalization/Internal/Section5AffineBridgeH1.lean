module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.Section2BoundaryTraceCharacterization
public import PaperFormalization.Internal.SmoothH1Realization
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Affine functions in H¹ and their traces

A smooth compactly supported cutoff of an affine function is an H¹ element whose trace is its restriction.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal Interval
open PaperFormalization

namespace PaperFormalization.Internal

section H1Part

/-- A smooth compactly supported function agreeing with a given smooth function on a ball. -/
theorem section5AffineBridge_cutoff_extension {d : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) (r : ℝ) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r, φ x = ℓ x := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  refine ⟨fun x => χ x * ℓ x, χ.contDiff.mul hℓ, χ.hasCompactSupport.mul_right, fun x hx => ?_⟩
  have hx' : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) χ.rIn := by
    have : ‖x‖ < r := by simpa using hx
    simp only [mem_closedBall_zero_iff, χ]
    linarith [le_abs_self r]
  simp [χ.one_of_mem_closedBall hx']

/-- Every smooth compactly supported function is represented in the H¹ closed subspace. -/
theorem section5AffineBridge_h1_of_smooth {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ v : ↥(Sobolev.h1_subspace Ω),
      ((v.val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] φ) ∧
      ((v.val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] gradient φ) := by
  obtain ⟨e, he, -⟩ := exists_linearMap_testFunction_h1_subspace Ω
  let φ' : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
    ⟨φ, hφ, hc, by simp⟩
  exact ⟨e φ', (he φ').1, (he φ').2⟩

/-- The chosen boundary trace of an H¹ element represented by a smooth compactly supported function
is that function, almost everywhere on the frontier. -/
theorem section5AffineBridge_trace_smooth {n : ℕ} (hn : 2 ≤ n)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (T : ↥(Sobolev.h1_subspace W) →L[ℝ] Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))))
    (hT : T = Section2.boundary_trace n hn W hb hl)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (v : ↥(Sobolev.h1_subspace W))
    (hv : (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] φ) :
    (T v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n))))] φ := by
  subst hT
  exact (Section2.boundary_trace_characterization n hn W hb hl
    (Section2.boundary_trace n hn W hb hl)).mpr rfl φ hφ hc v hv

theorem section5AffineBridge_coeFn_sub_map {X α : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : MeasurableSpace α} {μ : Measure α} (T : X →L[ℝ] Lp ℝ 2 μ) (u v : X) :
    (T (u - v) : α → ℝ) =ᵐ[μ] fun x => T u x - T v x := by
  rw [map_sub]
  exact Lp.coeFn_sub (T u) (T v)

theorem section5AffineBridge_trace_sub_affine {X α : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {m : MeasurableSpace α} {μ : Measure α} (T : X →L[ℝ] Lp ℝ 2 μ)
    (u v₀ : X) (φ ℓ : α → ℝ) (hv : (T v₀ : α → ℝ) =ᵐ[μ] φ) (hℓ : φ =ᵐ[μ] ℓ) :
    (T (u - v₀) : α → ℝ) =ᵐ[μ] fun x => T u x - ℓ x := by
  filter_upwards [section5AffineBridge_coeFn_sub_map T u v₀, hv, hℓ] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]

theorem section5AffineBridge_h1_fst_sub {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (p q : ↥(Sobolev.h1_subspace Ω)) :
    (((p - q).val.fst : EuclideanSpace ℝ (Fin d) → ℝ)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x => p.val.fst x - q.val.fst x :=
  Lp.coeFn_sub (p.val.fst) (q.val.fst)

theorem section5AffineBridge_h1_snd_sub {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (p q : ↥(Sobolev.h1_subspace Ω)) :
    (((p - q).val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x => p.val.snd x - q.val.snd x :=
  Lp.coeFn_sub (p.val.snd) (q.val.snd)

theorem section5AffineBridge_radius {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded S) :
    ∃ r : ℝ, ∀ x ∈ closure S, x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨C + 1, fun x hx => ?_⟩
  have h0 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) C :=
    closure_minimal (fun y hy => mem_closedBall_zero_iff.mpr (hC y hy)) isClosed_closedBall hx
  exact mem_ball_zero_iff.mpr (by have := mem_closedBall_zero_iff.mp h0; linarith)

theorem section5AffineBridge_affine_cutoff {d : ℕ} (c a : EuclideanSpace ℝ (Fin d)) (A r : ℝ) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r,
        φ x = A + inner ℝ c (x - a) ∧ gradient φ x = c := by
  let ℓ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => A + inner ℝ c (x - a)
  have hℓ : ContDiff ℝ ∞ ℓ :=
    contDiff_const.add (ContDiff.inner ℝ contDiff_const (contDiff_id.sub contDiff_const))
  have hgrad : ∀ x, gradient ℓ x = c := by
    intro x
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => inner ℝ c (x - a))
        (innerSL ℝ c) x := (innerSL ℝ c).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
    have h2 := h1.const_add A
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradient_left, h2.fderiv]
    simp
  refine (section5AffineBridge_cutoff_extension hℓ r).elim fun φ hφ => ?_
  refine ⟨φ, hφ.1, hφ.2.1, fun x hx => ⟨hφ.2.2 x hx, ?_⟩⟩
  have hev : φ =ᶠ[nhds x] ℓ := Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hφ.2.2
  have h1 : gradient φ x = gradient ℓ x := by
    simp only [gradient, hev.fderiv_eq]
  rw [h1, hgrad]

/-- A smooth cutoff of an affine function, as an H¹ element, with its weak gradient and trace. -/
theorem section5AffineBridge_affine_h1 {n : ℕ} (hn : 2 ≤ n)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (T : ↥(Sobolev.h1_subspace W) →L[ℝ] Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict (frontier (W : Set (EuclideanSpace ℝ (Fin n))))))
    (hT : T = Section2.boundary_trace n hn W hb hl)
    (c a : EuclideanSpace ℝ (Fin n)) (A : ℝ) :
    ∃ v₀ : ↥(Sobolev.h1_subspace W),
      ((v₀.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] fun x => A + inner ℝ c (x - a)) ∧
      ((v₀.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
        volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] fun _ => c) ∧
      ((T v₀ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (frontier (W : Set (EuclideanSpace ℝ (Fin n))))] fun x => A + inner ℝ c (x - a)) := by
  refine (section5AffineBridge_radius hb).elim fun r hr => ?_
  refine (section5AffineBridge_affine_cutoff c a A r).elim fun φ hφ => ?_
  refine (section5AffineBridge_h1_of_smooth W hφ.1 hφ.2.1).elim fun v₀ hv => ?_
  have hWm : MeasurableSet (W : Set (EuclideanSpace ℝ (Fin n))) := W.isOpen.measurableSet
  refine ⟨v₀, ?_, ?_, ?_⟩
  · filter_upwards [hv.1, ae_restrict_mem hWm] with x hx1 hx2
    rw [hx1]
    exact (hφ.2.2 x (hr x (subset_closure hx2))).1
  · filter_upwards [hv.2, ae_restrict_mem hWm] with x hx1 hx2
    rw [hx1]
    exact (hφ.2.2 x (hr x (subset_closure hx2))).2
  · have h2 := section5AffineBridge_trace_smooth hn W hb hl T hT hφ.1 hφ.2.1 v₀ hv.1
    filter_upwards [h2, ae_restrict_mem (μ := (Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n)))) (isClosed_frontier (s := (W : Set (EuclideanSpace ℝ (Fin n))))).measurableSet]
      with x hx1 hx2
    rw [hx1]
    exact (hφ.2.2 x (hr x (frontier_subset_closure hx2))).1

end H1Part

end PaperFormalization.Internal
