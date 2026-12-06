module

public import PaperFormalization.Internal.Section5UHStatementsG1
import PaperFormalization.Internal.Section5UHGlobalLocalStep
import PaperFormalization.Internal.Section5UHGlobalLocalLimit
import PaperFormalization.Internal.Section2PhaseGeometry
import PaperFormalization.Internal.Section2PhaseBoundary
import PaperFormalization.Internal.TraceLocalityRestriction
import PaperFormalization.Internal.Section2RegTraceRepresentative
import PaperFormalization.Internal.LipschitzBoundaryMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-!
# The global Robin solution is a local Robin solution on a full gap chart

`section5_global_to_local_robin` proves `section5_global_to_local_robin_statement`: cut off at
the lateral wall, apply the one-step identity, and pass to the limit.
-/

set_option autoImplicit false

public section

open Set Metric Filter PaperFormalization.Section3
open scoped Topology NNReal ContDiff
open PaperFormalization

namespace PaperFormalization.Internal

section Final

open MeasureTheory

/-- The face integrand of the local identity is integrable: on a measurable part `Γ` of the
frontiers of `W` and of `V`, the trace on `W` and an `L²(∂V)` function agreeing with `c` are
square integrable for the finite surface measure, and `ψ` is bounded near the closure of `W`. -/
theorem section5UH_face_integrable (n : ℕ) (hn : 2 ≤ n)
    (W V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W) (w : ↥(Sobolev.h1_subspace W))
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (hΓm : MeasurableSet Γ)
    (hΓW : Γ ⊆ frontier (W : Set (EuclideanSpace ℝ (Fin n))))
    (hΓV : Γ ⊆ frontier (V : Set (EuclideanSpace ℝ (Fin n))))
    (f : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (V : Set (EuclideanSpace ℝ (Fin n))))))
    (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (hc : ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict Γ,
      c x = f x)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : Continuous ψ) :
    Integrable (fun x => (Section2.boundary_trace n hn W hb hl w x - c x) * ψ x)
      ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict Γ) := by
  have hfrW := euclideanHausdorffMeasure_frontier_lt_top_of_has_lipschitz_boundary hb hl
  have : IsFiniteMeasure ((Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict Γ) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hΓW).trans_lt hfrW⟩
  have h1 := ((Lp.memLp (Section2.boundary_trace n hn W hb hl w)).mono_measure
    (Measure.restrict_mono_set _ hΓW)).integrable one_le_two
  have h2 := ((Lp.memLp f).mono_measure (Measure.restrict_mono_set _ hΓV)).integrable one_le_two
  have h3 : Integrable (fun x => Section2.boundary_trace n hn W hb hl w x - c x)
      ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict Γ) := by
    exact (h1.sub h2).congr ((Filter.EventuallyEq.refl _ _).sub (hc.mono fun x hx => hx.symm))
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hψ.continuousOn
  refine h3.mul_bdd (c := C) hψ.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hΓm] with x hx
  exact hC x (frontier_subset_closure (hΓW hx))

/-- The global Robin solution restricted to a full gap chart whose
faces lie on the inclusion boundaries is a Section 3 local Robin solution, with face datum the
continuous inclusion representative. -/
theorem section5_global_to_local_robin : section5_global_to_local_robin_statement := by
  intro n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk φ u hsol
    U ε R a Q h hε hR hh hWU hfaces W hb hl hWeq vMinus hvc hvae
  let UO : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
  let VO : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  have hVcoe : (VO : Set (EuclideanSpace ℝ (Fin n))) = (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1 :=
    TopologicalSpace.Opens.coe_sup _ _
  have hWU' : section3GapSet univ a Q ε R h 0 R ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) :=
    hWU
  have hWUO : W ≤ UO := fun x hx => hWU' (by rw [← hWeq]; exact hx)
  have hPG := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap
  have hUb := hPG.1.1
  have hUl := hPG.1.2
  have hVb := hPG.2.1
  have hVl := hPG.2.2
  refine Exists.elim (exists_h1_restriction_clm hWUO) fun Rr hRs => ?_
  have hRr := hRs.2
  let up : ↥(Sobolev.h1_subspace UO) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(Sobolev.h1_subspace VO) := ⟨u.val.snd, u.property.2⟩
  let w := Rr up
  have hw1 : (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ) := (hRr up).1
  have hw2 : (w.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict
      (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    (hRr up).2
  let g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun i t =>
    vMinus (a + Q.symm (WithLp.toLp 2 (t, (if i = 0 then ε / 2 else -ε / 2) + h i t)))
  have hg : ∀ i, ∀ x ∈ section3Graph a Q ε R h i, g i (Q (x - a)).fst = vMinus x := by
    intro i x hx
    show vMinus _ = vMinus x
    congr 1
    rw [← hx.2]
    have : WithLp.toLp 2 ((Q (x - a)).fst, (Q (x - a)).snd) = Q (x - a) := rfl
    rw [this, LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]
  have hWm : MeasurableSet (W : Set (EuclideanSpace ℝ (Fin n))) := W.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hGint : Integrable (w.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp w.val.snd).integrable one_le_two
  have hWR : ∀ x ∈ (W : Set (EuclideanSpace ℝ (Fin n))), ‖(Q (x - a)).fst‖ < R := by
    intro x hx
    rw [hWeq] at hx
    exact hx.2.1
  have hfrV : ∀ i, frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      frontier (VO : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hVcoe]
    exact section2_frontier_inclusion_subset_union n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap
  have hTm : (Section2.boundary_trace n hn VO hVb hVl um : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (VO : Set (EuclideanSpace ℝ (Fin n))))] vMinus := by
    have hcV : ContinuousOn vMinus (closure (VO : Set (EuclideanSpace ℝ (Fin n)))) := by
      rw [hVcoe, closure_union]
      exact (hvc 0).union_of_isClosed (hvc 1) isClosed_closure isClosed_closure
    exact section2_trace_continuous_representative n hn VO hVb hVl um vMinus hcV hvae
  have hΓm : ∀ i, MeasurableSet (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun i => (section5UH_graph_measurableSet a Q ε R h hh i).inter isClosed_frontier.measurableSet
  have hI2 : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → ∀ i : Fin 2,
      Integrable (fun x => (Section2.boundary_trace n hn W hb hl w x - g i (Q (x - a)).fst) * ψ x)
        ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))) := by
    intro ψ hψ i
    refine section5UH_face_integrable n hn W VO hb hl w _ (hΓm i) Set.inter_subset_right
      (fun x hx => hfrV i (hfaces i hx.1)) (Section2.boundary_trace n hn VO hVb hVl um)
      (fun x => g i (Q (x - a)).fst) ?_ hψ.continuous
    have hsub : section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))) ⊆
        frontier (VO : Set (EuclideanSpace ℝ (Fin n))) := fun x hx => hfrV i (hfaces i hx.1)
    filter_upwards [ae_restrict_mem (hΓm i),
      hTm.filter_mono (ae_mono (Measure.restrict_mono_set _ hsub))] with x hx hxT
    rw [hxT, hg i x hx.1]
  have hfinal : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ →
      (∀ x : EuclideanSpace ℝ (Fin n), ‖(Q (x - a)).fst‖ = R → ψ x = 0) →
      (∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), fderiv ℝ ψ x (w.val.snd x)) +
        ∑ i : Fin 2, γ⁻¹ * ∫ x in section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))),
          (Section2.boundary_trace n hn W hb hl w x - g i (Q (x - a)).fst) * ψ x
            ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))) = 0 := by
    intro ψ hψ hψwall
    exact section5UH_cutoff_identity_limit a Q hR hWm hb hWR hψ hψwall hGint γ
      (Measure.euclideanHausdorffMeasure (n - 1))
      (fun i => section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) hΓm
      (fun i x hx => hx.1.1)
      (fun i x => Section2.boundary_trace n hn W hb hl w x - g i (Q (x - a)).fst) (hI2 ψ hψ)
      (fun m => section5UH_global_local_step n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
        hD_inside hclearance hgap γ hγ k hk φ u hsol ε R a Q h hh hWU' hfaces W hb hl hWeq vMinus
        hvc hvae g hg w hw1 hw2 _ ((section5UHWallCutoff_contDiff a Q R m).mul hψ)
        (fun x hx => section5UHWallCutoff_tsupport a Q hR m x (tsupport_mul_subset_left hx)))
  exact ⟨w, hw1, fun ψ hψ hψwall => ⟨section5UH_fderiv_apply_integrable hWm hb hψ hGint,
    fun i => hI2 ψ hψ i, hfinal ψ hψ hψwall⟩⟩

end Final

end PaperFormalization.Internal

end
