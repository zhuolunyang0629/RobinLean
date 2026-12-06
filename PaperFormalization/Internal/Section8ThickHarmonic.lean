module

public import PaperFormalization.Frozen.Section8RobinVariable
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Internal.Section2PhaseGeometry
public import PaperFormalization.Internal.Section2PhaseBoundary
public import PaperFormalization.Internal.GT836BundleRLTrace
public import PaperFormalization.Internal.SmoothH1Realization
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-! # Section 8 THICK: weak harmonicity of the plus phase in the interior (variable bonding)

Variable-`γ` analogue of `section2_sep_holder_harmonic`: for a variable Robin solution, `u₊` is weakly
harmonic on every ball inside `U = Ω ∖ cl(D₀ ∪ D₁)`. A test `ψ` supported in the ball realised in `H¹(U)`
has vanishing trace on `∂Ω` and on every `∂Dᵢ` (trace locality), so every Robin integral
`∫ γᵢ⁻¹ (T₊u₊ − T₋u₋) T₊ψ` is zero, whatever `γᵢ` is. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

section RobinVar

variable {n : ℕ} {hn : 2 ≤ n} {Ω : 𝒪 n} {D : Fin 2 → 𝒪 n}
  {hΩb : Bornology.IsBounded (Ω : Set (𝔼 n))} {hΩL : Geometry.has_lipschitz_boundary Ω}
  {hDL : ∀ i, Geometry.has_lipschitz_boundary (D i)} {hDin : ∀ i, (D i : Set (𝔼 n)) ⊆ Ω}
  {hclear : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1,
    ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ ≤ dist x y}
  {hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (𝔼 n)), ∀ y ∈ (D 1 : Set (𝔼 n)), ε ≤ dist x y}
  {γ : Fin 2 → 𝔼 n → ℝ} {hγ : ∀ i, ∀ x ∈ frontier (D i : Set (𝔼 n)), 0 < γ i x}
  {k : Fin 2 → ℝ} {hk : ∀ i, 0 < k i}
  {φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
    (frontier (Ω : Set (𝔼 n))))}
  {u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1))}

/-- On a ball inside the plus phase the plus phase of a variable Robin solution is weakly harmonic
(smooth tests), in the form consumed by `gt836_v10_interior` with zero flux. -/
theorem section8_thick_harmonic
    (hsol : Section8.is_robin_variable_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (c : 𝔼 n) (ρ : ℝ)
    (hball : Metric.ball c ρ ⊆ (Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))
    (ψ : 𝔼 n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Metric.ball c ρ) :
    (∫ x, inner ℝ (u.val.fst.snd x) (gradient ψ x)
        ∂volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))) =
      ∫ x, (fun _ : 𝔼 n => (0 : ℝ)) x * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
        Measure (𝔼 n)).restrict
          (frontier ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))) := by
  classical
  let U : 𝒪 n := ⟨(Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1),
    Ω.isOpen.sdiff isClosed_closure⟩
  let g := section2_phase_geometry n Ω D hΩb hΩL hDL hDin hclear hgap
  obtain ⟨ρ', hρ', hsub'⟩ := exists_lt_subset_ball (isClosed_tsupport ψ) hψs
  obtain ⟨e, he, -⟩ := exists_linearMap_testFunction_h1_subspace U
  let Ψ : TestFunction (⊤ : 𝒪 n) ℝ ⊤ := ⟨ψ, hψ, hψc, by simp⟩
  have h1 := (he Ψ).1
  have h2 := (he Ψ).2
  have hv : ((e Ψ).val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict
      ((U : Set (𝔼 n)) \ Metric.closedBall c ρ')] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Set.sdiff_subset : (U : Set (𝔼 n)) \ Metric.closedBall c ρ' ⊆ U) h1,
      ae_restrict_mem (U.isOpen.measurableSet.diff measurableSet_closedBall)]
      with x hx hxm
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport fun h => hxm.2 (Metric.ball_subset_closedBall (hsub' h))
  have htz := GT836Bundle.rl_trace_ae_zero hn U g.1.1 g.1.2 c ρ ρ' hρ' (e Ψ) hv
  have hfΩ := section2_frontier_outer_subset n Ω D hΩb hΩL hDL hDin hclear hgap
  have hfD := section2_frontier_inclusion_subset_outer n Ω D hΩb hΩL hDL hDin hclear hgap
  have hmono : ∀ S : Set (𝔼 n), S ⊆ (Metric.ball c ρ)ᶜ ∩ frontier (U : Set (𝔼 n)) →
      ((boundary_trace n hn U g.1.1 g.1.2 (e Ψ) : 𝔼 n → ℝ) =ᵐ[(Measure.euclideanHausdorffMeasure
        (n - 1) : Measure (𝔼 n)).restrict S] 0) := fun S hS =>
    htz.filter_mono (ae_mono (Measure.restrict_mono_set _ hS))
  have hsubD : ∀ j : Fin 2, (D j : Set (𝔼 n)) ⊆ (D 0 : Set (𝔼 n)) ∪ D 1 :=
    Fin.forall_fin_two.2 ⟨Set.subset_union_left, Set.subset_union_right⟩
  have hΩball : frontier (Ω : Set (𝔼 n)) ⊆ (Metric.ball c ρ)ᶜ := by
    intro x hx hxb
    rw [Ω.isOpen.frontier_eq] at hx
    exact hx.2 ((hball hxb).1)
  have hΩtz : (boundary_trace n hn U g.1.1 g.1.2 (e Ψ) : 𝔼 n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (Ω : Set (𝔼 n)))] (fun _ => (0 : ℝ)) :=
    hmono _ fun x hx => ⟨hΩball hx, hfΩ hx⟩
  have hDtz : ∀ l : Fin 2, (boundary_trace n hn U g.1.1 g.1.2 (e Ψ) : 𝔼 n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (D l : Set (𝔼 n)))] (fun _ => (0 : ℝ)) := fun l =>
    hmono _ fun x hx => ⟨fun hxb => (hball hxb).2
      (closure_mono (hsubD l)
        (frontier_subset_closure hx)), hfD l hx⟩
  have h2' := (show _ ∧ _ ∧ _ from hsol).2.1 (e Ψ) hΩtz
  have hL0 : (∫ x, inner ℝ (u.val.fst.snd x) ((e Ψ).val.snd x)
      ∂volume.restrict (U : Set (𝔼 n))) = 0 := by
    rw [Finset.sum_eq_zero (fun l _ => ?_), add_zero] at h2'
    · exact h2'
    · apply integral_eq_zero_of_ae
      filter_upwards [hDtz l] with x hx
      simp only [U] at hx
      simp only [hx, mul_zero, Pi.zero_apply]
  have hcongr : (∫ x, inner ℝ (u.val.fst.snd x) (gradient ψ x)
      ∂volume.restrict (U : Set (𝔼 n))) =
      ∫ x, inner ℝ (u.val.fst.snd x) ((e Ψ).val.snd x) ∂volume.restrict (U : Set (𝔼 n)) := by
    apply integral_congr_ae
    filter_upwards [h2] with x hx
    rw [hx]
    rfl
  change (∫ x, inner ℝ (u.val.fst.snd x) (gradient ψ x) ∂volume.restrict (U : Set (𝔼 n))) = _
  rw [hcongr, hL0]
  simp

end RobinVar

end PaperFormalization.Internal

end
