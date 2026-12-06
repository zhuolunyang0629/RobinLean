module

public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.LipschitzBoundary
public import PaperFormalization.Frozen.Section2C1BetaNorm
public import PaperFormalization.Frozen.Section2C1BetaBoundaryCharacter
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
public import PaperFormalization.Internal.GT836InteriorStatements
public import PaperFormalization.Internal.GT836DirichletStatement
public import PaperFormalization.Internal.GT836DirichletMain
public import PaperFormalization.Internal.Section2PhaseGeometry
public import PaperFormalization.Internal.Section2TPAux
public import PaperFormalization.Internal.Section2TPHarmonic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith

/-! # Outer Dirichlet patches at the outer boundary

`section2TPV11Prop` is the part of `gt836_outer_dirichlet_statement` after `∃ C, 0 < C ∧`
(copied, lets kept), so `gt836_outer_dirichlet` gives it with its constant chosen first
(`section2_tp_v11`). At `a ∈ ∂Ω` the frozen `C¹,β` character of `Ω` at a radius `r ≤ 1/4` is a
chart of the plus phase `U` (the inclusions are `ρ > 1` away), the trace of `u₊` on `∂U ∩ B(a, r)`
is `φ = f = F` (any `C¹` extension `F` of `f`), and `u₊` is weakly harmonic against `C¹` tests in
`U ∩ B(a, r)`: the outer Dirichlet estimate bounds `u₊` on `U ∩ B(a, r/(8(M+1)))`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The outer Dirichlet estimate after its constant (the body of `gt836_outer_dirichlet_statement`
following `∃ C : ℝ, 0 < C ∧`, lets kept). -/
@[expose] def section2TPV11Prop (n : ℕ) (hn : 2 ≤ n) (β : NNReal) (r M C : ℝ) : Prop :=
  let E := fun n : ℕ => EuclideanSpace ℝ (Fin n)
  let O := fun n : ℕ => TopologicalSpace.Opens (E n)
  ∀ (W : O n) (hWb : Bornology.IsBounded (W : Set (E n)))
    (hWL : PaperFormalization.Geometry.has_lipschitz_boundary W)
    (a : E n), a ∈ frontier (W : Set (E n)) →
  ∀ (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (b : E (n - 1) → ℝ),
  b 0 = 0 → ContDiffOn ℝ 1 b (Metric.ball 0 r) →
  (Section3.section3SupNorm (Metric.ball 0 r) b +
    Section3.section3SupNorm (Metric.ball 0 r) (fderiv ℝ b) +
    Section3.section3HolderSeminorm β (Metric.ball 0 r) (fderiv ℝ b) ≤ ENNReal.ofReal M) →
  (∀ (y : E (n - 1)) (t : ℝ), ‖y‖ < r → |t| < r →
    (a + Q.symm (WithLp.toLp 2 (y, t)) ∈ (W : Set (E n)) ↔ b y < t)) →
  ∀ (u : ↥(Sobolev.h1_subspace W)) (F : E n → ℝ) (hF : ContDiff ℝ 1 F),
  let NF := Section2.section2C1BetaNorm β Set.univ
    ⟨F, fun x _ => hF.differentiable_one x⟩
  NF < ⊤ →
  let G := frontier (W : Set (E n)) ∩ Metric.ball a r
  (Section2.boundary_trace n hn W hWb hWL u : E n → ℝ) =ᵐ[
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict G] F →
  (∀ ψ : E n → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ (W : Set (E n)) ∩ Metric.ball a r →
    (∫ x, inner ℝ (u.val.snd x) (gradient ψ x)
      ∂volume.restrict (W : Set (E n))) = 0) →
  let S := (W : Set (E n)) ∩ Metric.ball a (r / (8 * (M + 1)))
  ∃ (v : E n → ℝ) (hv : ∀ x ∈ S, DifferentiableAt ℝ v x),
    ContDiffOn ℝ 1 v S ∧
    v =ᵐ[volume.restrict S] (u.val.fst : E n → ℝ) ∧
    Section2.section2C1BetaNorm β S ⟨v, hv⟩ ≤
      ENNReal.ofReal C *
        (eLpNorm u.val.fst ∞ (volume.restrict ((W : Set (E n)) ∩ Metric.ball a r)) + NF)

/-- The outer Dirichlet estimate with its constant chosen first. -/
theorem section2_tp_v11 (hGT : GT836V12.gt836_variable_statement) (n : ℕ) (hn : 2 ≤ n)
    (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1) (r M : ℝ) (hr : 0 < r) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ section2TPV11Prop n hn β r M C :=
  gt836_outer_dirichlet hGT n hn β hβ0 hβ1 r M hr hM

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

/-- The outer Dirichlet patch of the plus phase at an outer boundary point `a`, for any `C¹` extension `F`
of the Dirichlet datum `f` with finite ambient `C¹,β` norm. -/
theorem section2_tp_outer_patch
    (hsol : is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (β : ℝ≥0) (r M C : ℝ) (hr4 : r ≤ 1 / 4) (hV : section2TPV11Prop n hn β r M C)
    (hch : section2_c1beta_boundary_character β r M Ω) (ρ : ℝ) (hρ : 1 < ρ)
    (hcl : ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1, ∀ y ∈ frontier (Ω : Set (𝔼 n)), ρ ≤ dist x y)
    (f F : 𝔼 n → ℝ) (hF : ContDiff ℝ 1 F) (hFf : Set.EqOn F f (frontier (Ω : Set (𝔼 n))))
    (hf : f =ᵐ[((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n))))] (φ : 𝔼 n → ℝ))
    (hNF : section2C1BetaNorm β Set.univ ⟨F, fun x _ => hF.differentiable_one x⟩ < ⊤)
    (a : 𝔼 n) (ha : a ∈ frontier (Ω : Set (𝔼 n))) :
    ∃ (v : 𝔼 n → ℝ) (hv : ∀ x ∈ ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball a (r / (8 * (M + 1))), DifferentiableAt ℝ v x),
      ContDiffOn ℝ 1 v (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball a (r / (8 * (M + 1)))) ∧
      v =ᵐ[volume.restrict (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball a (r / (8 * (M + 1))))] (u.val.fst.fst : 𝔼 n → ℝ) ∧
      section2C1BetaNorm β (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
        Metric.ball a (r / (8 * (M + 1)))) ⟨v, hv⟩ ≤
        ENNReal.ofReal C * (eLpNorm (u.val.fst.fst : 𝔼 n → ℝ) ∞
          (volume.restrict (((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
            Metric.ball a r)) +
          section2C1BetaNorm β Set.univ ⟨F, fun x _ => hF.differentiable_one x⟩) := by
  let U' : 𝒪 n := ⟨(Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1),
    Ω.isOpen.sdiff isClosed_closure⟩
  let g := section2_phase_geometry n Ω D hΩb hΩL hDL hDin hclear hgap
  have hA : ∀ x ∈ (D 0 : Set (𝔼 n)) ∪ D 1, ρ ≤ dist x a := fun x hx => hcl x hx a ha
  have hch' := hch.2.2 a ha
  obtain ⟨Q, b, hb0, hbC, hbN, hg⟩ := hch'
  have h1 := (show _ ∧ _ ∧ _ from hsol).1
  have htrΩ : (boundary_trace n hn U' g.1.1 g.1.2 ⟨u.val.fst, u.property.1⟩ : 𝔼 n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (Ω : Set (𝔼 n)))] F := by
    filter_upwards [h1, hf, ae_restrict_mem isClosed_frontier.measurableSet] with x hx1 hx2 hx3
    exact hx1.trans (hx2.symm.trans (hFf hx3).symm)
  have hsub : frontier (U' : Set (𝔼 n)) ∩ Metric.ball a r ⊆ frontier (Ω : Set (𝔼 n)) :=
    fun z hz => section2_tp_frontier_subset _ _ Ω.isOpen a ρ hρ hA
      ⟨hz.1, Metric.ball_subset_ball (by linarith) hz.2⟩
  exact hV U' g.1.1 g.1.2 a (section2_tp_mem_frontier _ _ Ω.isOpen a ρ hρ hA ha) Q b hb0 hbC hbN
    (fun y t hy ht => (section2_tp_graph _ _ a ρ hρ hA Q y t r hr4 hy ht).trans (hg y t hy ht))
    ⟨u.val.fst, u.property.1⟩ F hF hNF (ae_restrict_of_ae_restrict_of_subset hsub htrΩ)
    (fun ψ hψ hψc hψs => section2_tp_harmonic_c1 hsol ψ hψ hψc (hψs.trans Set.inter_subset_left))

end RobinTP

end PaperFormalization.Internal

end
