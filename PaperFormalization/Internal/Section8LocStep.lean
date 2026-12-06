module

public import PaperFormalization.Frozen.Section8RobinVariable
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Internal.Section5UHGlobalLocalTest
public import PaperFormalization.Internal.Section5UHGlobalLocalAux
import PaperFormalization.Internal.Section2PhaseGeometry
import PaperFormalization.Internal.Section2PhaseBoundary
import PaperFormalization.Internal.TraceLocality
import PaperFormalization.Internal.Section2AdequacyHelpers
import PaperFormalization.Internal.Section2RegTraceRepresentative
import PaperFormalization.Internal.GapDomainBasic
import PaperFormalization.Internal.Section8LocFace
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
# One cut-off step of the variable global-to-local passage

The global weak Robin identity, tested with the outer-phase extension of a smooth function
supported over the open chart ball, is the local Robin identity on the gap chart: the outer
trace on the faces is the gap trace (trace locality) and the inclusion trace is the continuous
inclusion representative.
-/

set_option autoImplicit false

public section

open Set Metric Filter PaperFormalization.Section3
open scoped Topology NNReal ContDiff
open PaperFormalization

namespace PaperFormalization.Internal

section Step

open MeasureTheory

/-- One cut-off step of the global-to-local passage: for a smooth `Φ` supported over the open
chart ball, the global weak Robin identity tested with the extension of `Φ` from the gap gives the
local Robin identity for `Φ` on the gap chart. -/
theorem section8Loc_global_local_step
    (n : ℕ) (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hΩ_bounded : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩ_lipschitz : Geometry.has_lipschitz_boundary Ω)
    (hD_lipschitz : ∀ i, Geometry.has_lipschitz_boundary (D i))
    (hD_inside : ∀ i, (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω)
    (hclearance : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1,
      ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ ≤ dist x y)
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (D 0 : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ (D 1 : Set (EuclideanSpace ℝ (Fin n))), ε ≤ dist x y)
    (γ : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hγ : ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))), 0 < γ i x) (k : Fin 2 → ℝ) (hk : ∀ i, 0 < k i)
    (φ : Lp ℝ 2 ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (u : ↥(Sobolev.piecewise_h1_subspace Ω (D 0) (D 1)))
    (hsol : Section8.is_robin_variable_solution n hn Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
      hclearance hgap γ hγ k hk φ u)
    (ε R : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hh : ∀ i, ContinuousOn (h i) (ball 0 R))
    (hWU : section3GapSet univ a Q ε R h 0 R ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))
    (hfaces : ∀ i, section3Graph a Q ε R h i ⊆ frontier (D i : Set (EuclideanSpace ℝ (Fin n))))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hl : Geometry.has_lipschitz_boundary W)
    (hWeq : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet univ a Q ε R h 0 R)
    (vMinus : EuclideanSpace ℝ (Fin n) → ℝ)
    (hvc : ∀ i, ContinuousOn vMinus (closure (D i : Set (EuclideanSpace ℝ (Fin n)))))
    (hvae : vMinus =ᵐ[volume.restrict ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1)]
      (u.val.snd.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (g : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hg : ∀ i, ∀ x ∈ section3Graph a Q ε R h i, g i (Q (x - a)).fst = vMinus x)
    (w : ↥(Sobolev.h1_subspace W))
    (hw1 : (w.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      (u.val.fst.fst : EuclideanSpace ℝ (Fin n) → ℝ))
    (hw2 : (w.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict
      (W : Set (EuclideanSpace ℝ (Fin n)))] (u.val.fst.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (Φ : EuclideanSpace ℝ (Fin n) → ℝ) (hΦ : ContDiff ℝ ∞ Φ)
    (hΦR : ∀ x ∈ tsupport Φ, ‖(Q (x - a)).fst‖ < R) :
    (∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), fderiv ℝ Φ x (w.val.snd x)) +
      ∑ i : Fin 2, ∫ x in section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))),
        (γ i x)⁻¹ * ((Section2.boundary_trace n hn W hb hl w x - g i (Q (x - a)).fst) * Φ x)
          ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))) = 0 := by
  let H : Measure (EuclideanSpace ℝ (Fin n)) := Measure.euclideanHausdorffMeasure (n - 1)
  let UO : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨(Ω : Set (EuclideanSpace ℝ (Fin n))) \ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1),
      Ω.isOpen.sdiff isClosed_closure⟩
  let VO : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := D 0 ⊔ D 1
  have hPG := section2_phase_geometry n Ω D hΩ_bounded hΩ_lipschitz
    hD_lipschitz hD_inside hclearance hgap
  have hUb := hPG.1.1
  have hUl := hPG.1.2
  have hVb := hPG.2.1
  have hVl := hPG.2.2
  have hrob := hsol.2.1
  let up : ↥(Sobolev.h1_subspace UO) := ⟨u.val.fst, u.property.1⟩
  let um : ↥(Sobolev.h1_subspace VO) := ⟨u.val.snd, u.property.2⟩
  let Tp := Section2.boundary_trace n hn UO hUb hUl
  let Tm := Section2.boundary_trace n hn VO hVb hVl
  -- phase geometry
  have hfrU : ∀ i, frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier (UO : Set (EuclideanSpace ℝ (Fin n))) :=
    section2_frontier_inclusion_subset_outer n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
      hclearance hgap
  have hVcoe : (VO : Set (EuclideanSpace ℝ (Fin n))) = (D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1 :=
    TopologicalSpace.Opens.coe_sup _ _
  have hfrV : ∀ i, frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier (VO : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hVcoe]
    exact section2_frontier_inclusion_subset_union n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
      hclearance hgap
  have hfrΩ : frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier (UO : Set (EuclideanSpace ℝ (Fin n))) :=
    section2_frontier_outer_subset n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside hclearance hgap
  have hclD : ∀ i, closure (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω :=
    section2_closure_inclusion_subset n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz hD_inside
      hclearance hgap
  have hdisj := section2_closure_inclusions_disjoint n Ω D hΩ_bounded hΩ_lipschitz hD_lipschitz
    hD_inside hclearance hgap
  have hclDU : ∀ i, closure (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
    intro i
    apply closure_mono
    intro y hy
    fin_cases i
    exacts [Or.inl hy, Or.inr hy]
  have hgraphU : ∀ i, ∀ x ∈ section3Graph a Q ε R h i, x ∉ (UO : Set (EuclideanSpace ℝ (Fin n))) :=
    fun i x hx hxU => hxU.2 (hclDU i (frontier_subset_closure (hfaces i hx)))
  have hWUO : W ≤ UO := fun x hx => hWU (by rw [← hWeq]; exact hx)
  have hWb : Bornology.IsBounded (section3GapSet univ a Q ε R h 0 R) := hWeq ▸ hb
  -- the global test function
  refine Exists.elim (section5UH_step_test hn Ω UO hUb hUl hfrΩ a Q ε R h hh hWU
    (fun y hy => (hWU hy).1) hgraphU
    (fun i x hx => hclD i (frontier_subset_closure (hfaces i hx))) hWb hΦ hΦR) fun G hGs => ?_
  refine Exists.elim hGs fun v hvs => ?_
  have hG2 := hvs.1
  have hG3 := hvs.2.1
  have hG4a := hvs.2.2.1
  have hG4b := hvs.2.2.2.1
  have hv2 := hvs.2.2.2.2.1
  have hTv := hvs.2.2.2.2.2.1
  have hTv0 := hvs.2.2.2.2.2.2
  have hid : (∫ x, inner ℝ (u.val.fst.snd x) (v.val.snd x) ∂volume.restrict (UO : Set (EuclideanSpace ℝ (Fin n)))) +
      ∑ i : Fin 2, ∫ x, (γ i x)⁻¹ * ((Tp up x - Tm um x) * Tp v x)
        ∂H.restrict (frontier (D i : Set (EuclideanSpace ℝ (Fin n)))) = 0 :=
    hrob v hTv0
  -- bulk term
  have hbulk : (∫ x, inner ℝ (u.val.fst.snd x) (v.val.snd x) ∂volume.restrict (UO : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), fderiv ℝ Φ x (w.val.snd x) :=
    section5UH_step_bulk UO W hWUO G Φ _ _ _
      (fun x hxU hxW => hG4a x hxU (by rw [← hWeq]; exact hxW))
      (fun x hxU hxW => hG4b x hxU (by rw [← hWeq]; exact hxW)) hv2 hw2
  -- face terms
  have hTm : (Tm um : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[H.restrict (frontier (VO : Set (EuclideanSpace ℝ (Fin n))))] vMinus := by
    have hcV : ContinuousOn vMinus (closure (VO : Set (EuclideanSpace ℝ (Fin n)))) := by
      rw [hVcoe, closure_union]
      exact (hvc 0).union_of_isClosed (hvc 1) isClosed_closure isClosed_closure
    exact section2_trace_continuous_representative n hn VO hVb hVl um vMinus hcV hvae
  have hTW := boundary_trace_ae_eq_of_le hn hWUO hb hl hUb hUl up w hw1
  have hGzero := section5UH_step_gzero a Q ε R h hh D W (UO : Set (EuclideanSpace ℝ (Fin n))) G hfrU hG3
    (fun y hy => (hWU hy).2) hfaces hWeq hdisj
  have hface : ∀ i : Fin 2, (∫ x, (γ i x)⁻¹ * ((Tp up x - Tm um x) * Tp v x)
      ∂H.restrict (frontier (D i : Set (EuclideanSpace ℝ (Fin n))))) =
      ∫ x in section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))),
        (γ i x)⁻¹ * ((Section2.boundary_trace n hn W hb hl w x - g i (Q (x - a)).fst) * Φ x) ∂H := by
    intro i
    have hfaceWU : section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))) ⊆
        frontier (W : Set (EuclideanSpace ℝ (Fin n))) ∩ frontier (UO : Set (EuclideanSpace ℝ (Fin n))) :=
      fun x hx => ⟨hx.2, hfrU i (hfaces i hx.1)⟩
    exact section8Loc_face_term H (fun x => (γ i x)⁻¹) _ _ isClosed_frontier.measurableSet
      ((section5UH_graph_measurableSet a Q ε R h hh i).inter isClosed_frontier.measurableSet)
      (fun x hx => hfaces i hx.1)
      (hTm.filter_mono (ae_mono (Measure.restrict_mono_set _ (hfrV i))))
      (hTv.filter_mono (ae_mono (Measure.restrict_mono_set _ (hfrU i))))
      (hTW.filter_mono (ae_mono (Measure.restrict_mono_set H hfaceWU))).symm (hGzero i)
      (fun x hx => hG2 x (by rw [← hWeq]; exact frontier_subset_closure hx.2))
      (fun x hx => hg i x hx.1)
  have hsum : (∑ i : Fin 2, ∫ x, (γ i x)⁻¹ * ((Tp up x - Tm um x) * Tp v x)
      ∂H.restrict (frontier (D i : Set (EuclideanSpace ℝ (Fin n))))) =
      ∑ i : Fin 2, ∫ x in section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))),
        (γ i x)⁻¹ * ((Section2.boundary_trace n hn W hb hl w x - g i (Q (x - a)).fst) * Φ x) ∂H :=
    Finset.sum_congr rfl fun i _ => hface i
  exact (congrArg₂ (· + ·) hbulk hsum).symm.trans hid

end Step

end PaperFormalization.Internal

end
