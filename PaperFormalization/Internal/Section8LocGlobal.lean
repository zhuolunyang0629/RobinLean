module

public import PaperFormalization.Internal.Section8StatementsTop
public import PaperFormalization.Internal.Section8LocStep
public import PaperFormalization.Internal.Section8LocLimit
import PaperFormalization.Internal.Section8LocLimit
import PaperFormalization.Internal.Section2PhaseGeometry
import PaperFormalization.Internal.Section2PhaseBoundary
import PaperFormalization.Internal.TraceLocalityRestriction
import PaperFormalization.Internal.Section2RegTraceRepresentative
import PaperFormalization.Internal.LipschitzBoundaryMeasure
import PaperFormalization.Internal.Section5UHGlobalLocal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The global variable solution is a variable local solution

Pattern of `section5_global_to_local_robin`: cut off at the lateral wall, apply the one-step
identity (`section8Loc_global_local_step`), pass to the limit with the constant weight `1` and the
face coefficient `f i x = (γ i x)⁻¹ * (T w x - g i t)`.
-/

set_option autoImplicit false

public section

open Set Metric Filter PaperFormalization.Section3
open scoped Topology NNReal ContDiff
open PaperFormalization PaperFormalization.Internal.A52

namespace PaperFormalization.Internal

section Final

open MeasureTheory

/-- The inverse bonding weight is bounded on the (compact) frontier of `D i`. -/
theorem section8Loc_weight_bound (n : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (γ : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hγ : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), 0 < γ i x)
    (hγc : ∀ i, ContinuousOn (γ i) (frontier (D i : Set (EuclideanSpace ℝ (Fin n))))) (i : Fin 2) :
    ∃ C : ℝ, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), ‖(γ i x)⁻¹‖ ≤ C := by
  have hDb : Bornology.IsBounded (D i : Set (EuclideanSpace ℝ (Fin n))) :=
    hΩ_bounded.subset (hD_inside i)
  have hcpt : IsCompact (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hDb.closure.subset frontier_subset_closure)
  exact hcpt.exists_bound_of_continuousOn ((hγc i).inv₀ fun x hx => (hγ i x hx).ne')

/-- Final assembly of the global-to-local passage: pass from the global weights `γ i x` to the chart weights. -/
theorem section8Loc_finish (n : ℕ) (hn : 2 ≤ n)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (γ : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (w : ↥(Sobolev.h1_subspace W))
    (hΓm : ∀ i, MeasurableSet (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))))
    (hGint : Integrable (w.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))))
    (hWm : MeasurableSet (W : Set (EuclideanSpace ℝ (Fin n))))
    (hΓ : ∀ i, ∀ x ∈ section3Graph a Q ε R h i,
      s8FacePull n a Q ε h γ i (Q (x - a)).fst = γ i x)
    (hwint : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → ∀ i : Fin 2,
      Integrable (fun x => (γ i x)⁻¹ * ((Section2.boundary_trace n hn W hb hl w x -
        g i (Q (x - a)).fst) * ψ x))
        ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))))
    (hfinal : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ →
      (∀ x : EuclideanSpace ℝ (Fin n), ‖(Q (x - a)).fst‖ = R → ψ x = 0) →
      (∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), fderiv ℝ ψ x (w.val.snd x)) +
        ∑ i : Fin 2, ∫ x in section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))),
          (γ i x)⁻¹ * ((Section2.boundary_trace n hn W hb hl w x - g i (Q (x - a)).fst) * ψ x)
            ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))) = 0) :
    s8LocalSol n hn W hb hl a Q ε R (s8FacePull n a Q ε h γ) h g w := by
  unfold s8LocalSol
  dsimp only
  intro ψ hψ hψwall
  have hae : ∀ i : Fin 2, ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) :
      Measure (EuclideanSpace ℝ (Fin n))).restrict (section3Graph a Q ε R h i ∩
        frontier (W : Set (EuclideanSpace ℝ (Fin n)))),
      (γ i x)⁻¹ * ((Section2.boundary_trace n hn W hb hl w x - g i (Q (x - a)).fst) * ψ x) =
      (s8FacePull n a Q ε h γ i (Q (x - a)).fst)⁻¹ *
        ((Section2.boundary_trace n hn W hb hl w x - g i (Q (x - a)).fst) * ψ x) := by
    intro i
    filter_upwards [ae_restrict_mem (hΓm i)] with x hx
    rw [hΓ i x hx.1]
  refine ⟨section5UH_fderiv_apply_integrable hWm hb hψ hGint, fun i => ?_, ?_⟩
  · exact (hwint ψ hψ i).congr (hae i)
  · exact section8Loc_sum_zero _ _ _ (fun i => (integral_congr_ae (hae i)).symm)
      (hfinal ψ hψ hψwall)

theorem section8_global_to_local : A52.s8_global_to_local_statement := by
  intro n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap γ hγ k hk φ u hγc hsol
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
  have hchart : ∀ i, ∀ x ∈ section3Graph a Q ε R h i,
      a + Q.symm (WithLp.toLp 2 ((Q (x - a)).fst, (if i = 0 then ε / 2 else -ε / 2) +
        h i (Q (x - a)).fst)) = x := by
    intro i x hx
    rw [← hx.2]
    have : WithLp.toLp 2 ((Q (x - a)).fst, (Q (x - a)).snd) = Q (x - a) := rfl
    rw [this, LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]
  have hg : ∀ i, ∀ x ∈ section3Graph a Q ε R h i, g i (Q (x - a)).fst = vMinus x := by
    intro i x hx
    show vMinus _ = vMinus x
    rw [hchart i x hx]
  have hΓ : ∀ i, ∀ x ∈ section3Graph a Q ε R h i,
      s8FacePull n a Q ε h γ i (Q (x - a)).fst = γ i x := by
    intro i x hx
    show γ i _ = γ i x
    rw [hchart i x hx]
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
  have hwbd : ∀ i, ∃ C : ℝ, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), ‖(γ i x)⁻¹‖ ≤ C :=
    fun i => section8Loc_weight_bound n Ω D hΩ_bounded hD_inside γ hγ hγc i
  have hwint : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → ∀ i : Fin 2,
      Integrable (fun x => (γ i x)⁻¹ * ((Section2.boundary_trace n hn W hb hl w x -
        g i (Q (x - a)).fst) * ψ x))
        ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))))) := by
    intro ψ hψ i
    obtain ⟨C, hC⟩ := hwbd i
    have hsub : section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))) ⊆
        frontier (D i : Set (EuclideanSpace ℝ (Fin n))) := fun x hx => hfaces i hx.1
    exact section8Loc_weight_integrable (hΓm i)
      (((hγc i).inv₀ fun x hx => (hγ i x hx).ne').mono hsub) (fun x hx => hC x (hsub hx))
      (hI2 ψ hψ i)
  have hstep : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ →
      (∀ x : EuclideanSpace ℝ (Fin n), ‖(Q (x - a)).fst‖ = R → ψ x = 0) → ∀ m : ℕ,
      (∫ x in (W : Set (EuclideanSpace ℝ (Fin n))),
        fderiv ℝ (fun y => section5UHWallCutoff a Q R m y * ψ y) x (w.val.snd x)) +
        ∑ i : Fin 2, ∫ x in section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))),
          (γ i x)⁻¹ * ((Section2.boundary_trace n hn W hb hl w x - g i (Q (x - a)).fst) *
            (section5UHWallCutoff a Q R m x * ψ x))
            ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))) = 0 :=
    fun ψ hψ _ m => section8Loc_global_local_step n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
      hD_inside hclearance hgap γ hγ k hk φ u hsol ε R a Q h hh hWU' hfaces W hb hl hWeq vMinus
      hvc hvae g hg w hw1 hw2 (fun y => section5UHWallCutoff a Q R m y * ψ y)
      ((section5UHWallCutoff_contDiff a Q R m).mul hψ)
      (fun x hx => section5UHWallCutoff_tsupport a Q hR m x (tsupport_mul_subset_left hx))
  have hfinal : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ →
      (∀ x : EuclideanSpace ℝ (Fin n), ‖(Q (x - a)).fst‖ = R → ψ x = 0) →
      (∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), fderiv ℝ ψ x (w.val.snd x)) +
        ∑ i : Fin 2, ∫ x in section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))),
          (γ i x)⁻¹ * ((Section2.boundary_trace n hn W hb hl w x - g i (Q (x - a)).fst) * ψ x)
            ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))) = 0 :=
    fun ψ hψ hψwall => section8Loc_limit a Q hR hWm hb hWR hψ hψwall hGint
      (Measure.euclideanHausdorffMeasure (n - 1))
      (fun i => section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n)))) hΓm
      (fun i x hx => hx.1.1) (fun i x => (γ i x)⁻¹)
      (fun i x => Section2.boundary_trace n hn W hb hl w x - g i (Q (x - a)).fst)
      (hwint ψ hψ) (hstep ψ hψ hψwall)
  exact ⟨w, hw1, section8Loc_finish n hn W hb hl a Q ε R h γ g w hΓm hGint hWm hΓ hwint hfinal⟩

end Final

end PaperFormalization.Internal

end
