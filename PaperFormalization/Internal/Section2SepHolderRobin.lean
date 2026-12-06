module

public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.PiecewiseH1Subspace
public import PaperFormalization.Internal.Section2PhaseGeometry
public import PaperFormalization.Internal.GT836InteriorStatements
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PaperFormalization.Internal.GT836BundleRL
import PaperFormalization.Internal.GT836BundleRepresentativesGluing
import PaperFormalization.Internal.GT836ConormalCoverInterior
import PaperFormalization.Internal.Section2LinfBound
import PaperFormalization.Internal.Section2RegHelpersTraceContraction
import PaperFormalization.Internal.Section2PhaseBoundary
import PaperFormalization.Internal.SmoothH1Realization
import PaperFormalization.Internal.Section2SepHolderAux
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separated local Hölder estimate: Robin-solution inputs (harmonicity on interior balls, boundary-patch flux data, `C¹` representative)

From `is_robin_solution`: (i) the plus phase is weakly harmonic on every ball inside `U` (the local Robin identity with a
smooth test realised in `H¹(U)`); (ii) the inputs of the matrix local Hölder estimate at a boundary patch — the Robin flux
`q = -γ⁻¹(T₊u₊ - T₋u₋)` is measurable with `|q| ≤ (2/γ)‖φ‖∞` (the L∞ bound + trace contraction)
and the local identity holds with the surface measure restricted to the patch ball (local Robin identity + trace
locality); (iii) a `C¹` representative of `u₊` on all of `U` (interior estimate on small balls + gluing of representatives). -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

section Robin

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

/-- On a ball inside the plus phase the plus phase is weakly harmonic (smooth tests), in the form
consumed by `gt836_v10_interior` with zero flux. -/
theorem section2_sep_holder_harmonic
    (hsol : is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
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
  have hUΩ : Metric.ball c ρ ⊆ (Ω : Set (𝔼 n)) := hball.trans Set.sdiff_subset
  have hdisj : ∀ l : Fin 2, l ≠ 0 → Disjoint (Metric.ball c ρ) (closure (D l : Set (𝔼 n))) := by
    intro l _
    refine Set.disjoint_left.2 fun x hx hxl => (hball hx).2 ?_
    have hDsub : ∀ j : Fin 2, (D j : Set (𝔼 n)) ⊆ (D 0 : Set (𝔼 n)) ∪ D 1 :=
      Fin.forall_fin_two.2 ⟨Set.subset_union_left, Set.subset_union_right⟩
    exact closure_mono (hDsub l) hxl
  have hRL := GT836Bundle.section2_matrix_local_identity n hn Ω D hΩb hΩL hDL hDin hclear hgap
    γ hγ k hk φ u hsol 0 c ρ ρ' hρ' hUΩ hdisj (e Ψ) hv
  have htz := GT836Bundle.rl_trace_ae_zero hn U g.1.1 g.1.2 c ρ ρ' hρ' (e Ψ) hv
  have hfD : frontier (D 0 : Set (𝔼 n)) ⊆ (Metric.ball c ρ)ᶜ ∩ frontier (U : Set (𝔼 n)) := by
    intro x hx
    refine ⟨fun hxb => (hball hxb).2
      (closure_mono Set.subset_union_left (frontier_subset_closure hx)), ?_⟩
    exact section2_frontier_inclusion_subset_outer n Ω D hΩb hΩL hDL hDin hclear hgap 0 hx
  have hzero := ae_restrict_of_ae_restrict_of_subset hfD htz
  have hL0 : (∫ x, inner ℝ (u.val.fst.snd x) ((e Ψ).val.snd x)
      ∂volume.restrict (U : Set (𝔼 n))) = 0 := by
    rw [hRL]
    apply integral_eq_zero_of_ae
    filter_upwards [hzero] with x hx
    exact mul_eq_zero_of_right _ hx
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

/-- The inputs of the matrix local Hölder estimate at a boundary patch: measurability and `L∞` bound of the Robin flux, and the
local identity with the surface measure restricted to the patch. -/
theorem section2_sep_holder_mx_inputs
    (hsol : is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u)
    (hΩc : IsConnected (Ω : Set (𝔼 n))) (hDc : ∀ i, IsConnected (D i : Set (𝔼 n)))
    (i : Fin 2) (z : 𝔼 n) (ρ ρ' : ℝ) (hρ : ρ' < ρ)
    (hball : Metric.ball z ρ ⊆ (Ω : Set (𝔼 n)))
    (hdisj : ∀ l : Fin 2, l ≠ i → Disjoint (Metric.ball z ρ) (closure (D l : Set (𝔼 n))))
    (hfin : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n)))) ≠ ⊤)
    (Di : Set (𝔼 n)) (hDi : (D i : Set (𝔼 n)) = Di) :
    let g := section2_phase_geometry n Ω D hΩb hΩL hDL hDin hclear hgap
    let U : 𝒪 n := ⟨(Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
    let up : ↥(Sobolev.h1_subspace U) := ⟨u.val.fst, u.property.1⟩
    let um : ↥(Sobolev.h1_subspace (D 0 ⊔ D 1)) := ⟨u.val.snd, u.property.2⟩
    let q : 𝔼 n → ℝ := fun x => -γ⁻¹ * (boundary_trace n hn U g.1.1 g.1.2 up x -
      boundary_trace n hn (D 0 ⊔ D 1) g.2.1 g.2.2 um x)
    let σD := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier Di ∩ Metric.ball z ρ)
    let Φ := (eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (Ω : Set (𝔼 n))))).toReal
    AEStronglyMeasurable q σD ∧ (∀ᵐ x ∂σD, |q x| ≤ 2 / γ * Φ) ∧
    ∀ v : ↥(Sobolev.h1_subspace U),
      (v.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict ((U : Set (𝔼 n)) \ Metric.closedBall z ρ')] 0 →
      (∫ x, inner ℝ (u.val.fst.snd x) (v.val.snd x) ∂volume.restrict (U : Set (𝔼 n))) =
        ∫ x, q x * (boundary_trace n hn U g.1.1 g.1.2 v : 𝔼 n → ℝ) x ∂σD := by
  subst hDi
  intro g U up um q σD Φ
  have hMeas := section2_boundary_measure_le n Ω D hΩb hΩL hDL hDin hclear hgap
  have hσD : σD ≤ (Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
      (frontier (D i : Set (𝔼 n))) := Measure.restrict_mono Set.inter_subset_left le_rfl
  have hDU := hσD.trans (hMeas.2 i).1
  have hDV := hσD.trans (hMeas.2 i).2
  refine ⟨?_, ?_, ?_⟩
  · have hp : AEStronglyMeasurable (boundary_trace n hn U g.1.1 g.1.2 up : 𝔼 n → ℝ) σD :=
      (Lp.aestronglyMeasurable _).mono_measure hDU
    have hm : AEStronglyMeasurable
        (boundary_trace n hn (D 0 ⊔ D 1) g.2.1 g.2.2 um : 𝔼 n → ℝ) σD :=
      (Lp.aestronglyMeasurable _).mono_measure hDV
    exact (hp.sub hm).const_mul _
  · have hlinf := section2_linf_bound_of_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap
      hΩc hDc γ hγ k hk φ u hsol
    have hTp := section2_trace_linf_contraction n hn U g.1.1 g.1.2 up
    have hTm := section2_trace_linf_contraction n hn (D 0 ⊔ D 1) g.2.1 g.2.2 um
    have hφ : eLpNorm φ ∞ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (Ω : Set (𝔼 n)))) = ENNReal.ofReal Φ := (ENNReal.ofReal_toReal hfin).symm
    have hΦ : 0 ≤ Φ := ENNReal.toReal_nonneg
    have hp : eLpNorm (boundary_trace n hn U g.1.1 g.1.2 up : 𝔼 n → ℝ) ∞ σD ≤ ENNReal.ofReal Φ :=
      (eLpNorm_mono_measure _ hDU).trans (hTp.trans (hlinf.1.trans hφ.le))
    have hm : eLpNorm (boundary_trace n hn (D 0 ⊔ D 1) g.2.1 g.2.2 um : 𝔼 n → ℝ) ∞ σD ≤
        ENNReal.ofReal Φ :=
      (eLpNorm_mono_measure _ hDV).trans (hTm.trans (hlinf.2.trans hφ.le))
    filter_upwards [section2_sep_holder_ae_abs_le hΦ hp, section2_sep_holder_ae_abs_le hΦ hm]
      with x hx1 hx2
    exact section2_sep_holder_abs_flux hγ hx1 hx2
  · intro v hv
    have hRL := GT836Bundle.section2_matrix_local_identity n hn Ω D hΩb hΩL hDL hDin hclear hgap
      γ hγ k hk φ u hsol i z ρ ρ' hρ hball hdisj v hv
    refine hRL.trans ?_
    have htz := GT836Bundle.rl_trace_ae_zero hn U g.1.1 g.1.2 z ρ ρ' hρ v hv
    have hsub : (Metric.ball z ρ)ᶜ ∩ frontier (D i : Set (𝔼 n)) ⊆
        (Metric.ball z ρ)ᶜ ∩ frontier (U : Set (𝔼 n)) :=
      Set.inter_subset_inter_right _
        (section2_frontier_inclusion_subset_outer n Ω D hΩb hΩL hDL hDin hclear hgap i)
    exact section2_sep_holder_integral_restrict _ _ _ Metric.isOpen_ball.measurableSet q _
      (ae_restrict_of_ae_restrict_of_subset hsub htz)

/-- A `C¹` representative of the plus phase on all of `U` (interior estimate on small balls + gluing of representatives). -/
theorem section2_sep_holder_c1_rep (hGT : GT836V12.gt836_variable_statement)
    (β : ℝ≥0) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hsol : is_robin_solution n hn Ω D hΩb hΩL hDL hDin hclear hgap γ hγ k hk φ u) :
    ∃ w : 𝔼 n → ℝ,
      ContDiffOn ℝ 1 w ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1)) ∧
      w =ᵐ[volume.restrict ((Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1))]
        (u.val.fst.fst : 𝔼 n → ℝ) := by
  classical
  let U : 𝒪 n := ⟨(Ω : Set (𝔼 n)) \ closure ((D 0 : Set (𝔼 n)) ∪ D 1),
    Ω.isOpen.sdiff isClosed_closure⟩
  have hδ : ∀ y : ↥(U : Set (𝔼 n)), ∃ δ > 0, Metric.ball (y : 𝔼 n) δ ⊆ U :=
    fun y => Metric.isOpen_iff.1 U.isOpen y y.2
  choose δ hδ0 hδU using hδ
  have hrep : ∀ y : ↥(U : Set (𝔼 n)), ∃ v : 𝔼 n → ℝ,
      ContDiffOn ℝ 1 v (Metric.ball (y : 𝔼 n) (δ y / 2)) ∧
      v =ᵐ[volume.restrict (Metric.ball (y : 𝔼 n) (δ y / 2))] (u.val.fst.fst : 𝔼 n → ℝ) := by
    intro y
    obtain ⟨C, -, hV⟩ := gt836_v10_interior hGT n hn β hβ0 hβ1 (δ y / 2) (by linarith [hδ0 y])
    have hsub : Metric.ball (y : 𝔼 n) (2 * (δ y / 2)) ⊆
        (U : Set (𝔼 n)) ∩ Metric.ball (y : 𝔼 n) (δ y) := by
      rw [show 2 * (δ y / 2) = δ y by ring]
      exact Set.subset_inter (hδU y) le_rfl
    obtain ⟨v, -, hvC, hvae, -⟩ := hV U ⟨u.val.fst, u.property.1⟩ (fun _ => 0) y y (δ y) hsub
      (fun ψ hψ hψc hψs => section2_sep_holder_harmonic hsol y (δ y) (hδU y) ψ hψ hψc hψs)
    exact ⟨v, hvC, hvae⟩
  choose v hvC hvae using hrep
  obtain ⟨w, hwC, hwae, -⟩ := GT836Bundle.representatives_gluing n (↥(U : Set (𝔼 n))) U
    (fun y => ⟨Metric.ball (y : 𝔼 n) (δ y / 2), Metric.isOpen_ball⟩) (u.val.fst.fst : 𝔼 n → ℝ) v
    (fun y => (Metric.ball_subset_ball (by linarith [hδ0 y])).trans (hδU y))
    (fun x hx => ⟨⟨x, hx⟩, Metric.mem_ball_self (by linarith [hδ0 ⟨x, hx⟩])⟩) hvC hvae
  exact ⟨w, hwC, hwae⟩

end Robin

end PaperFormalization.Internal

end
