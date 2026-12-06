module

public import PaperFormalization.Frozen.Section2RobinSolution
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Internal.Section5UHGlobalLocalTest
import PaperFormalization.Internal.Section2PhaseGeometry
import PaperFormalization.Internal.Section2PhaseBoundary
import PaperFormalization.Internal.TraceLocality
import PaperFormalization.Internal.Section2AdequacyHelpers
import PaperFormalization.Internal.Section2RegTraceRepresentative
import PaperFormalization.Internal.GapDomainBasic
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
# Auxiliary lemmas for the cut-off step (global to local Robin problem)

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

section Aux

open MeasureTheory

/-- The bulk term of the step identity: the global inner product against the extended test gradient
is the local pairing of `fderiv Φ` with the restricted gradient. -/
theorem section5UH_step_bulk {n : ℕ} (UO W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hWUO : W ≤ UO) (G Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (U1 wd vd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hG4a : ∀ x ∈ (UO : Set (EuclideanSpace ℝ (Fin n))), x ∈ (W : Set (EuclideanSpace ℝ (Fin n))) →
      gradient G x = gradient Φ x)
    (hG4b : ∀ x ∈ (UO : Set (EuclideanSpace ℝ (Fin n))), x ∉ (W : Set (EuclideanSpace ℝ (Fin n))) →
      gradient G x = 0)
    (hv2 : vd =ᵐ[volume.restrict (UO : Set (EuclideanSpace ℝ (Fin n)))] gradient G)
    (hw2 : wd =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))] U1) :
    (∫ x, inner ℝ (U1 x) (vd x) ∂volume.restrict (UO : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), fderiv ℝ Φ x (wd x) := by
  have hWm : MeasurableSet (W : Set (EuclideanSpace ℝ (Fin n))) := W.isOpen.measurableSet
  have hpt : ∀ x ∈ (UO : Set (EuclideanSpace ℝ (Fin n))), inner ℝ (U1 x) (gradient G x) =
      (W : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun y => inner ℝ (U1 y) (gradient Φ y)) x := by
    intro x hxU
    by_cases hxW : x ∈ (W : Set (EuclideanSpace ℝ (Fin n)))
    · rw [Set.indicator_of_mem hxW (fun y => inner ℝ (U1 y) (gradient Φ y)), hG4a x hxU hxW]
    · rw [Set.indicator_of_notMem hxW (fun y => inner ℝ (U1 y) (gradient Φ y)), hG4b x hxU hxW]
      exact inner_zero_right _
  have e1 : (∫ x, inner ℝ (U1 x) (vd x) ∂volume.restrict (UO : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ x in (UO : Set (EuclideanSpace ℝ (Fin n))), (W : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun y => inner ℝ (U1 y) (gradient Φ y)) x := by
    refine integral_congr_ae ?_
    filter_upwards [hv2, ae_restrict_mem UO.isOpen.measurableSet] with x hx hxU
    rw [hx]
    exact hpt x hxU
  have e2 : (∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), inner ℝ (U1 x) (gradient Φ x)) =
      ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))), fderiv ℝ Φ x (wd x) := by
    refine integral_congr_ae ?_
    filter_upwards [hw2] with x hx
    rw [hx, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  rw [e1, setIntegral_indicator hWm, Set.inter_eq_right.mpr hWUO, e2]

/-- The outer-phase test function vanishes on the part of an inclusion frontier outside the
local face. -/
theorem section5UH_step_gzero {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hh : ∀ i, ContinuousOn (h i) (ball 0 R))
    (D : Fin 2 → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (UOs : Set (EuclideanSpace ℝ (Fin n))) (G : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfrU : ∀ i, frontier (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier UOs)
    (hG3 : ∀ x ∈ closure UOs, G x ≠ 0 →
      x ∈ closure (section3GapSet univ a Q ε R h 0 R) ∧ ‖(Q (x - a)).fst‖ < R)
    (hWC : ∀ y ∈ section3GapSet univ a Q ε R h 0 R,
      y ∉ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1))
    (hfaces : ∀ i, section3Graph a Q ε R h i ⊆ frontier (D i : Set (EuclideanSpace ℝ (Fin n))))
    (hWeq : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet univ a Q ε R h 0 R)
    (hdisj : Disjoint (closure (D 0 : Set (EuclideanSpace ℝ (Fin n))))
      (closure (D 1 : Set (EuclideanSpace ℝ (Fin n))))) :
    ∀ i, ∀ x ∈ frontier (D i : Set (EuclideanSpace ℝ (Fin n))),
      x ∉ section3Graph a Q ε R h i ∩ frontier (W : Set (EuclideanSpace ℝ (Fin n))) → G x = 0 := by
  have hclDU : ∀ i, closure (D i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) := by
    intro i
    apply closure_mono
    intro y hy
    fin_cases i
    exacts [Or.inl hy, Or.inr hy]
  intro i x hxD hxF
  by_contra hne
  obtain ⟨hxW, hxR⟩ := hG3 x (frontier_subset_closure (hfrU i hxD)) hne
  have hxcl : x ∈ closure ((D 0 : Set (EuclideanSpace ℝ (Fin n))) ∪ D 1) :=
    hclDU i (frontier_subset_closure hxD)
  rcases section5UH_closure_gap_cases a Q ε R h hh hxW hxR with hx' | hx' | hx'
  · exact hWC _ hx' hxcl
  · by_cases hi : i = 0
    · subst hi
      refine hxF ⟨hx', ?_⟩
      rw [W.isOpen.frontier_eq, hWeq]
      exact ⟨hxW, fun hxW' => hWC _ hxW' hxcl⟩
    · have hi1 : i = 1 := by revert hi; fin_cases i <;> simp
      subst hi1
      exact Set.disjoint_left.mp hdisj (frontier_subset_closure (hfaces 0 hx'))
        (frontier_subset_closure hxD)
  · by_cases hi : i = 1
    · subst hi
      refine hxF ⟨hx', ?_⟩
      rw [W.isOpen.frontier_eq, hWeq]
      exact ⟨hxW, fun hxW' => hWC _ hxW' hxcl⟩
    · have hi0 : i = 0 := by revert hi; fin_cases i <;> simp
      subst hi0
      exact Set.disjoint_left.mp hdisj (frontier_subset_closure hxD)
        (frontier_subset_closure (hfaces 1 hx'))

/-- The extended test function, its `H¹` representative and the vanishing of the outer trace on
the frontier of the outer region. -/
theorem section5UH_step_test {n : ℕ} (hn : 2 ≤ n)
    (Ω UO : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hUb : Bornology.IsBounded (UO : Set (EuclideanSpace ℝ (Fin n))))
    (hUl : Geometry.has_lipschitz_boundary UO)
    (hfrΩ : frontier (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier (UO : Set (EuclideanSpace ℝ (Fin n))))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hh : ∀ i, ContinuousOn (h i) (ball 0 R))
    (hWU : section3GapSet univ a Q ε R h 0 R ⊆ (UO : Set (EuclideanSpace ℝ (Fin n))))
    (hWΩ : section3GapSet univ a Q ε R h 0 R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hgraphU : ∀ i, ∀ x ∈ section3Graph a Q ε R h i, x ∉ (UO : Set (EuclideanSpace ℝ (Fin n))))
    (hgraphΩ : ∀ i, section3Graph a Q ε R h i ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hWb : Bornology.IsBounded (section3GapSet univ a Q ε R h 0 R))
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦR : ∀ x ∈ tsupport Φ, ‖(Q (x - a)).fst‖ < R) :
    ∃ G : EuclideanSpace ℝ (Fin n) → ℝ, ∃ v : ↥(Sobolev.h1_subspace UO),
      (∀ x ∈ closure (section3GapSet univ a Q ε R h 0 R), G x = Φ x) ∧
      (∀ x ∈ closure (UO : Set (EuclideanSpace ℝ (Fin n))), G x ≠ 0 →
        x ∈ closure (section3GapSet univ a Q ε R h 0 R) ∧ ‖(Q (x - a)).fst‖ < R) ∧
      (∀ x ∈ (UO : Set (EuclideanSpace ℝ (Fin n))), x ∈ section3GapSet univ a Q ε R h 0 R →
        gradient G x = gradient Φ x) ∧
      (∀ x ∈ (UO : Set (EuclideanSpace ℝ (Fin n))), x ∉ section3GapSet univ a Q ε R h 0 R →
        gradient G x = 0) ∧
      ((v.val.snd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
        volume.restrict (UO : Set (EuclideanSpace ℝ (Fin n)))] gradient G) ∧
      ((Section2.boundary_trace n hn UO hUb hUl v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (frontier (UO : Set (EuclideanSpace ℝ (Fin n))))] G) ∧
      ((Section2.boundary_trace n hn UO hUb hUl v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin n))))] 0) := by
  refine Exists.elim (section5UH_gap_test_exists UO hUl a Q ε R h hh hWU hgraphU hWb hΦ hΦR)
    fun G hGs => ?_
  have hG : ContDiff ℝ ∞ G := hGs.1
  have hGc : HasCompactSupport G := hGs.2.1
  have hG2 := hGs.2.2.1
  have hG3 := hGs.2.2.2.1
  have hG4a := hGs.2.2.2.2.1
  have hG4b := hGs.2.2.2.2.2
  refine Exists.elim (Section2Adequacy.test_in_h1 UO hG hGc) fun v hvs => ?_
  have hv1 := hvs.1
  have hv2 := hvs.2
  have hTv : (Section2.boundary_trace n hn UO hUb hUl v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (UO : Set (EuclideanSpace ℝ (Fin n))))] G :=
    Section2Adequacy.boundary_trace_has_characterization n hn UO hUb hUl G hG hGc v hv1
  refine ⟨G, v, hG2, hG3, hG4a, hG4b, hv2, hTv, ?_⟩
  have h1 := hTv.filter_mono (ae_mono (Measure.restrict_mono_set
    (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))) hfrΩ))
  filter_upwards [h1, ae_restrict_mem isClosed_frontier.measurableSet] with x hx hxΩ
  refine hx.trans ?_
  show G x = 0
  by_contra hne
  obtain ⟨hxW, hxR⟩ := hG3 x (frontier_subset_closure (hfrΩ hxΩ)) hne
  have hxin : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    rcases section5UH_closure_gap_cases a Q ε R h hh hxW hxR with hx' | hx' | hx'
    · exact hWΩ hx'
    · exact hgraphΩ 0 hx'
    · exact hgraphΩ 1 hx'
  rw [Ω.isOpen.frontier_eq] at hxΩ
  exact hxΩ.2 hxin

end Aux

end PaperFormalization.Internal

end
