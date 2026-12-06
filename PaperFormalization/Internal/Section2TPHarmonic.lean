module

public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.Section2BoundaryTraceCharacterization
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Internal.Section2PhaseGeometry
public import PaperFormalization.Internal.Section2PhaseBoundary
public import PaperFormalization.Internal.SmoothH1Realization
public import PaperFormalization.Internal.GT836BundleStatements
public import PaperFormalization.Internal.GT836BundleC1TestExtension
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Algebra.Support

/-! # The plus phase is weakly harmonic against tests supported inside `U`

From `is_robin_solution`: an ambient smooth test `ψ` with compact `tsupport ψ ⊆ U` is realised in
`H¹(U)` with boundary trace `ψ|∂U = 0` (trace characterization), so it is admissible (zero trace on
`∂Ω`) and the Robin terms on `∂Dᵢ ⊆ ∂U` vanish; the `C¹` test extension (`gt836_c1_test_extension`)
passes to `C¹` tests, the form consumed by the outer Dirichlet estimate. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The Robin terms vanish when the trace of the test vanishes on both inclusion frontiers. -/
theorem section2_tp_robin_sum_zero {α : Type*} [MeasurableSpace α] (γ : ℝ) (μ : Fin 2 → Measure α)
    (A T : α → ℝ) (hT : ∀ i, T =ᵐ[μ i] fun _ => (0 : ℝ)) (I : ℝ)
    (h : I + ∑ i : Fin 2, γ⁻¹ * ∫ x, A x * T x ∂μ i = 0) : I = 0 := by
  have hz : ∀ i : Fin 2, (∫ x, A x * T x ∂μ i) = 0 := fun i => by
    apply integral_eq_zero_of_ae
    filter_upwards [hT i] with x hx
    rw [hx, mul_zero]
    rfl
  simpa [hz] using h

section RobinTP

variable {n : ℕ} {hn : 2 ≤ n} {Ω : 𝒪 n} {D : Fin 2 → 𝒪 n}
  {hΩb : Bornology.IsBounded (Ω : Set (𝔼 n))} {hΩL : Geometry.has_lipschitz_boundary Ω}
  {hDL : ∀ i, Geometry.has_lipschitz_boundary (D i)} {hDin : ∀ i, (D i : Set (𝔼 n)) ⊆ Ω}
  {hclear : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1,
    ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ ≤ dist x y}
  {hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (𝔼 n)), ∀ y ∈ (D 1 : Set (𝔼 n)), ε ≤ dist x y}
  {γ : ℝ} {hγ : 0 < γ} {k : Fin 2 → ℝ} {hk : ∀ i, 0 < k i}
  {φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
    (frontier (Ω : Set (𝔼 n))))}
  {u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))}

/-- Smooth tests with compact support inside `U`. -/
theorem section2_tp_harmonic_smooth
    (hsol : is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (ψ : 𝔼 n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ (Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) :
    (∫ x, inner ℝ (u.val.fst.snd x) (gradient ψ x)
        ∂volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))) = 0 := by
  classical
  let U : 𝒪 n := ⟨(Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1),
    Ω.isOpen.sdiff isClosed_closure⟩
  let g := section2_phase_geometry n Ω D hΩb hΩL hDL hDin hclear hgap
  obtain ⟨e, he, -⟩ := exists_linearMap_testFunction_h1_subspace U
  let Ψ : TestFunction (⊤ : 𝒪 n) ℝ ⊤ := ⟨ψ, hψ, hψc, by simp⟩
  have htr := (boundary_trace_characterization n hn U g.1.1 g.1.2
    (boundary_trace n hn U g.1.1 g.1.2)).mpr rfl ψ hψ hψc (e Ψ) (he Ψ).1
  have hz : (boundary_trace n hn U g.1.1 g.1.2 (e Ψ) : 𝔼 n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (U : Set (𝔼 n)))] fun _ => (0 : ℝ) := by
    filter_upwards [htr, ae_restrict_mem isClosed_frontier.measurableSet] with x hx hxf
    rw [hx]
    rw [U.isOpen.frontier_eq] at hxf
    exact image_eq_zero_of_notMem_tsupport fun h => hxf.2 (hψs h)
  have hfΩ := section2_frontier_outer_subset n Ω D hΩb hΩL hDL hDin hclear hgap
  have hfD := section2_frontier_inclusion_subset_outer n Ω D hΩb hΩL hDL hDin hclear hgap
  have h2 := (show _ ∧ _ ∧ _ from hsol).2.1 (e Ψ) (ae_restrict_of_ae_restrict_of_subset hfΩ hz)
  have hI := section2_tp_robin_sum_zero γ
    (fun i => (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (D i : Set (𝔼 n)))) _ _
    (fun i => ae_restrict_of_ae_restrict_of_subset (hfD i) hz) _ h2
  change (∫ x, inner ℝ (u.val.fst.snd x) (gradient ψ x) ∂volume.restrict (U : Set (𝔼 n))) = 0
  refine (integral_congr_ae ?_).trans hI
  filter_upwards [(he Ψ).2] with x hx
  rw [hx]
  rfl

/-- `C¹` tests with compact support inside `U` (the `C¹` test extension applied to the smooth case). -/
theorem section2_tp_harmonic_c1
    (hsol : is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (ψ : 𝔼 n → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ (Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) :
    (∫ x, inner ℝ (u.val.fst.snd x) (gradient ψ x)
        ∂volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))) = 0 := by
  let U : 𝒪 n := ⟨(Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1),
    Ω.isOpen.sdiff isClosed_closure⟩
  have h := GT836Bundle.gt836_c1_test_extension n U U (u.val.fst.snd : 𝔼 n → 𝔼 n)
    (fun _ => (0 : ℝ)) 0 (Lp.memLp _)
    (fun K _ _ => ⟨by simp, integrableOn_zero⟩)
    (fun ψ' hψ' hψ'c hψ's => by
      rw [integral_zero_measure]
      exact section2_tp_harmonic_smooth hsol ψ' hψ' hψ'c hψ's)
    ψ hψ hψc hψs
  rw [integral_zero_measure] at h
  exact h

end RobinTP

end PaperFormalization.Internal

end
