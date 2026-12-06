module

public import PaperFormalization.Internal.Section2SepRegularityProps
public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import PaperFormalization.Internal.Section8StatementsGlobal
import PaperFormalization.Internal.Section8Sep0Patch
import PaperFormalization.Internal.Section8Sep0Harmonic
import PaperFormalization.Internal.Section2SepRegularityAux
import PaperFormalization.Internal.Section2SepHolderRobin
import PaperFormalization.Internal.Section2SepHolderAux
import PaperFormalization.Internal.Section2RegTraceRepresentative
import PaperFormalization.Internal.Section2PhaseBoundary
import PaperFormalization.Internal.Section2PhaseGeometry
import PaperFormalization.Internal.SmoothH1Realization
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.Algebra.Support

/-! # Separated estimate, variable `γ`: the conormal identity of the plus phase near `∂Dᵢ`

Variable-`γ` copy of `Section2SepRegularityFlux`: the local Robin identity (via `section8_sep0_mx_inputs`), the trace of a smooth
test function and the local trace identification on both phases give the conormal identity with the
flux `-γᵢ(x)⁻¹ (v₊ - v₋)` built from representatives continuous up to `∂Dᵢ` near the base point. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

open PaperFormalization.Internal.A52

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

section Robin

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

/-- The conormal identity of the plus phase near a boundary point `a ∈ ∂Dᵢ`, with the flux
`-γ⁻¹ (v₊ - v₋)` built from representatives `v₊`, `v₋` continuous up to `∂Dᵢ` near `a` (local Robin identity + the
local trace identification on both sides + the trace of a smooth test function). -/
theorem section8_sepv_flux
    (hsol : Section8.is_robin_variable_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (hΩc : IsConnected (Ω : Set (𝔼 n))) (hDc : ∀ i, IsConnected (D i : Set (𝔼 n)))
    (hfin : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))) ≠ ⊤)
    (hT1 : section2SepRegLocalTraceProp) (hLINF : s8_linf_statement)
    (γ₀ Λ : ℝ) (hγ₀ : 0 < γ₀) (hγb : ∀ i, ∀ x ∈ frontier (D i : Set (𝔼 n)), γ₀ ≤ γ i x)
    (hγL : ∀ i, ∀ x ∈ frontier (D i : Set (𝔼 n)), ∀ y ∈ frontier (D i : Set (𝔼 n)),
      |γ i x - γ i y| ≤ Λ * dist x y)
    (i : Fin 2) (a : 𝔼 n) (R ρ : ℝ) (hρR : ρ < R)
    (hball : Metric.ball a R ⊆ (Ω : Set (𝔼 n)))
    (hdisj : ∀ l : Fin 2, l ≠ i → Disjoint (Metric.ball a R) (closure (D l : Set (𝔼 n))))
    (vp vm : 𝔼 n → ℝ)
    (hvpc : ContinuousOn vp (closure ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
      Metric.ball a R))
    (hvpae : vp =ᵐ[volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))]
      (u.val.fst.fst : 𝔼 n → ℝ))
    (hvmc : ContinuousOn vm (closure (D i : Set (𝔼 n))))
    (hvmae : vm =ᵐ[volume.restrict ((D 0 : Set (𝔼 n)) ∪ D 1)] (u.val.snd.fst : 𝔼 n → ℝ))
    (ψ : 𝔼 n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Metric.ball a ρ) :
    (∫ x, inner ℝ (u.val.fst.snd x) (gradient ψ x)
        ∂volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))) =
      ∫ x, (-(γ i x)⁻¹ * (vp x - vm x)) * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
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
      ((U : Set (𝔼 n)) \ Metric.closedBall a ρ')] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Set.sdiff_subset : (U : Set (𝔼 n)) \ Metric.closedBall a ρ' ⊆ U) h1,
      ae_restrict_mem (U.isOpen.measurableSet.diff measurableSet_closedBall)]
      with x hx hxm
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport fun h =>
      hxm.2 (Metric.ball_subset_closedBall (hsub' h))
  have hballρ : Metric.ball a ρ ⊆ (Ω : Set (𝔼 n)) :=
    (Metric.ball_subset_ball hρR.le).trans hball
  have hdisjρ : ∀ l : Fin 2, l ≠ i → Disjoint (Metric.ball a ρ) (closure (D l : Set (𝔼 n))) :=
    fun l hl => (hdisj l hl).mono_left (Metric.ball_subset_ball hρR.le)
  have hγc : ∀ j, ContinuousOn (γ j) (frontier (D j : Set (𝔼 n))) := fun j =>
    section8_sep0_continuousOn _ (γ j) Λ (hγL j)
  have hlinf := hLINF n hn Ω D hΩb hΩL hDL hDin hclear hgap hΩc hDc γ hγ k hk φ u hγc hsol
  dsimp only at hlinf
  obtain ⟨-, -, hid⟩ := section8_sep0_mx_inputs hsol hlinf γ₀ hγ₀ hγb hγc i a ρ ρ' hρ' hballρ
    hdisjρ hfin _ rfl
  have hRL := hid (e Ψ) hv
  have hTψ : (boundary_trace n hn U g.1.1 g.1.2 (e Ψ) : 𝔼 n → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (U : Set (𝔼 n)))] ψ :=
    section2_trace_continuous_representative n hn U g.1.1 g.1.2 (e Ψ) ψ
      hψ.continuous.continuousOn h1.symm
  have hΓc : IsClosed (frontier (D i : Set (𝔼 n)) ∩ Metric.closedBall a ρ) :=
    isClosed_frontier.inter Metric.isClosed_closedBall
  have hΓR : frontier (D i : Set (𝔼 n)) ∩ Metric.closedBall a ρ ⊆ Metric.ball a R :=
    fun x hx => Metric.closedBall_subset_ball hρR hx.2
  have hΓU : frontier (D i : Set (𝔼 n)) ∩ Metric.closedBall a ρ ⊆ frontier (U : Set (𝔼 n)) :=
    fun x hx => section2_frontier_inclusion_subset_outer n Ω D hΩb hΩL hDL hDin hclear hgap i hx.1
  have hΓV : frontier (D i : Set (𝔼 n)) ∩ Metric.closedBall a ρ ⊆
      frontier ((D 0 ⊔ D 1 : 𝒪 n) : Set (𝔼 n)) :=
    fun x hx => section2_frontier_inclusion_subset_union n Ω D hΩb hΩL hDL hDin hclear hgap i hx.1
  have hvmc' : ContinuousOn vm (closure ((D 0 ⊔ D 1 : 𝒪 n) : Set (𝔼 n)) ∩ Metric.ball a R) := by
    refine hvmc.mono ?_
    rintro x ⟨hx, hxR⟩
    have hx' : x ∈ closure ((D 0 : Set (𝔼 n)) ∪ D 1) := hx
    rw [closure_union] at hx'
    have key : ∀ l : Fin 2, x ∈ closure (D l : Set (𝔼 n)) → x ∈ closure (D i : Set (𝔼 n)) := by
      intro l hl
      by_cases hli : l = i
      · rw [← hli]; exact hl
      · exact absurd hl (Set.disjoint_left.1 (hdisj l hli) hxR)
    rcases hx' with h | h
    · exact key 0 h
    · exact key 1 h
  have hTp := hT1 n hn U g.1.1 g.1.2 (frontier (D i : Set (𝔼 n)) ∩ Metric.closedBall a ρ)
    ⟨u.val.fst, u.property.1⟩ vp hΓc hΓU ⟨Metric.ball a R, Metric.isOpen_ball, hΓR, hvpc⟩ hvpae
  have hTm := hT1 n hn (D 0 ⊔ D 1) g.2.1 g.2.2
    (frontier (D i : Set (𝔼 n)) ∩ Metric.closedBall a ρ)
    ⟨u.val.snd, u.property.2⟩ vm hΓc hΓV ⟨Metric.ball a R, Metric.isOpen_ball, hΓR, hvmc'⟩ hvmae
  have hσΓ : (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (D i : Set (𝔼 n)) ∩ Metric.ball a ρ) ≤
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (D i : Set (𝔼 n)) ∩ Metric.closedBall a ρ) :=
    Measure.restrict_mono (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall) le_rfl
  have hσU : (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (D i : Set (𝔼 n)) ∩ Metric.ball a ρ) ≤
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (U : Set (𝔼 n))) :=
    Measure.restrict_mono (show frontier (D i : Set (𝔼 n)) ∩ Metric.ball a ρ ⊆
      frontier (U : Set (𝔼 n)) from fun x hx => hΓU ⟨hx.1, Metric.ball_subset_closedBall hx.2⟩)
      le_rfl
  have hfr := section2_sep_reg_frontier_ball Ω D i
    (section2_frontier_inclusion_subset_outer n Ω D hΩb hΩL hDL hDin hclear hgap i)
    (section2_frontier_outer_phase_subset n Ω D hΩb hΩL hDL hDin hclear hgap)
    (Metric.ball a ρ) hballρ hdisjρ
  have hzero : ψ =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      ((Metric.ball a ρ)ᶜ ∩
        frontier ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)))] 0 :=
    ae_restrict_of_forall_mem (measurableSet_ball.compl.inter isClosed_frontier.measurableSet)
      fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx.1 (hψs h)
  calc (∫ x, inner ℝ (u.val.fst.snd x) (gradient ψ x)
        ∂volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)))
      = ∫ x, inner ℝ (u.val.fst.snd x) ((e Ψ).val.snd x)
          ∂volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) := by
        apply integral_congr_ae
        filter_upwards [h2] with x hx
        rw [hx]
        rfl
    _ = _ := hRL
    _ = ∫ x, (-(γ i x)⁻¹ * (vp x - vm x)) * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict (frontier (D i : Set (𝔼 n)) ∩ Metric.ball a ρ) := by
        apply integral_congr_ae
        filter_upwards [hTp.filter_mono (MeasureTheory.ae_mono hσΓ),
          hTm.filter_mono (MeasureTheory.ae_mono hσΓ),
          hTψ.filter_mono (MeasureTheory.ae_mono hσU)] with x hp hm hψx
        exact section2_sep_reg_mul_congr (γ i x) hp hm hψx
    _ = ∫ x, (-(γ i x)⁻¹ * (vp x - vm x)) * ψ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
          Measure (𝔼 n)).restrict
            (frontier ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∩
              Metric.ball a ρ) := by
        rw [hfr]
    _ = _ := (section2_sep_holder_integral_restrict _
        (frontier ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)))
        (Metric.ball a ρ) measurableSet_ball (fun x => -(γ i x)⁻¹ * (vp x - vm x)) ψ hzero).symm

end Robin

end PaperFormalization.Internal

end
