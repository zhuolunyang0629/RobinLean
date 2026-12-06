module

public import PaperFormalization.Internal.Section5UHGlobalLocalSide
public import PaperFormalization.Internal.Section5UHGlobalLocalCutoff
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import PaperFormalization.Internal.GapDomainBasic
import PaperFormalization.Internal.CompactSmoothCutoff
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
# Extension of gap test functions to the outer phase

A smooth function supported over the open chart ball is extended from the closure of the gap
by zero to a compactly supported smooth function on the outer phase closure; the face graphs
are measurable.
-/

set_option autoImplicit false

public section

open Set Metric Filter PaperFormalization.Section3
open scoped Topology NNReal ContDiff

namespace PaperFormalization.Internal

section Test

variable {n : ℕ}

/-- The face graphs over the open chart ball are measurable. -/
theorem section5UH_graph_measurableSet (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hh : ∀ i, ContinuousOn (h i) (ball 0 R)) (i : Fin 2) :
    MeasurableSet (section3Graph a Q ε R h i) := by
  set c : ℝ := if i = 0 then ε / 2 else -ε / 2
  have hS : IsOpen {x : EuclideanSpace ℝ (Fin n) | ‖(Q (x - a)).fst‖ < R} :=
    isOpen_lt (continuous_norm.comp (section5UH_chart_fst_continuous a Q)) continuous_const
  have hO := (section5UH_isOpen_above a Q R c (hh i)).union (section5UH_isOpen_below a Q R c (hh i))
  have heq : section3Graph a Q ε R h i = {x : EuclideanSpace ℝ (Fin n) | ‖(Q (x - a)).fst‖ < R} \
      ({x | ‖(Q (x - a)).fst‖ < R ∧ c + h i (Q (x - a)).fst < (Q (x - a)).snd} ∪
        {x | ‖(Q (x - a)).fst‖ < R ∧ (Q (x - a)).snd < c + h i (Q (x - a)).fst}) := by
    ext x
    simp only [section3Graph, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union, not_or, not_and,
      not_lt]
    constructor
    · rintro ⟨hx, he⟩
      exact ⟨hx, fun _ => (le_of_eq he), fun _ => (le_of_eq he.symm)⟩
    · rintro ⟨hx, h1, h2⟩
      exact ⟨hx, le_antisymm (h1 hx) (h2 hx)⟩
  rw [heq]
  exact hS.measurableSet.diff hO.measurableSet

/-- The global test function attached to a smooth function supported over the open chart ball:
it agrees with `Φ` on the closure of the gap, is supported (on the outer phase closure) in the
closure of the gap, and its gradient on the outer phase is `∇Φ` on the gap and zero off it. -/
theorem section5UH_gap_test_exists (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hUl : PaperFormalization.Geometry.has_lipschitz_boundary U) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hh : ∀ i, ContinuousOn (h i) (ball 0 R))
    (hWU : section3GapSet univ a Q ε R h 0 R ⊆ U)
    (hgraph : ∀ i, ∀ x ∈ section3Graph a Q ε R h i, x ∉ (U : Set (EuclideanSpace ℝ (Fin n))))
    (hWb : Bornology.IsBounded (section3GapSet univ a Q ε R h 0 R))
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦR : ∀ x ∈ tsupport Φ, ‖(Q (x - a)).fst‖ < R) :
    ∃ G : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      (∀ x ∈ closure (section3GapSet univ a Q ε R h 0 R), G x = Φ x) ∧
      (∀ x ∈ closure (U : Set (EuclideanSpace ℝ (Fin n))), G x ≠ 0 →
        x ∈ closure (section3GapSet univ a Q ε R h 0 R) ∧ ‖(Q (x - a)).fst‖ < R) ∧
      (∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin n))), x ∈ section3GapSet univ a Q ε R h 0 R →
        gradient G x = gradient Φ x) ∧
      (∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin n))), x ∉ section3GapSet univ a Q ε R h 0 R →
        gradient G x = 0) := by
  set Wg := section3GapSet univ a Q ε R h 0 R with hWg
  have hWo : IsOpen Wg := section3_gap_set_isOpen a Q ε R h hh
  set K₁ := closure Wg ∩ tsupport Φ with hK₁def
  set K₂ := closure ((U : Set (EuclideanSpace ℝ (Fin n))) \ Wg) ∩ tsupport Φ with hK₂def
  have hK₁ : IsCompact K₁ := hWb.isCompact_closure.inter_right (isClosed_tsupport Φ)
  have hK₂ : IsClosed K₂ := isClosed_closure.inter (isClosed_tsupport Φ)
  have hK : K₁ ⊆ K₂ᶜ := by
    rintro x ⟨hxW, hxΦ⟩ ⟨hx2, -⟩
    obtain ⟨N, hN, hNU⟩ :=
      section5UH_gap_one_sided U hUl a Q ε R h hh hWU hgraph hxW (hΦR x hxΦ)
    obtain ⟨y, hyN, hyU, hyW⟩ := mem_closure_iff_nhds.1 hx2 N hN
    exact hyW (hNU ⟨hyN, hyU⟩)
  obtain ⟨η, hη, hηc, hηs, hη1, -, -⟩ :=
    exists_contDiff_compact_cutoff_of_isCompact
      (U := (⟨K₂ᶜ, hK₂.isOpen_compl⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))) hK₁ hK
  have hη1' : ∀ x ∈ K₁, η x = 1 := fun x hx => hη1.self_of_nhdsSet hx
  have hT2 : ∀ x ∈ closure Wg, η x * Φ x = Φ x := by
    intro x hx
    by_cases hΦx : Φ x = 0
    · rw [hΦx, mul_zero]
    · rw [hη1' x ⟨hx, subset_tsupport _ hΦx⟩, one_mul]
  have hT3 : ∀ x ∈ closure (U : Set (EuclideanSpace ℝ (Fin n))), η x * Φ x ≠ 0 →
      x ∈ closure Wg ∧ ‖(Q (x - a)).fst‖ < R := by
    intro x hxU hG
    have hηx : η x ≠ 0 := left_ne_zero_of_mul hG
    have hΦx : Φ x ≠ 0 := right_ne_zero_of_mul hG
    have hxΦ : x ∈ tsupport Φ := subset_tsupport _ hΦx
    refine ⟨?_, hΦR x hxΦ⟩
    have hxK₂ : x ∉ K₂ := hηs (subset_tsupport _ hηx)
    have hcl : closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆
        closure Wg ∪ closure ((U : Set (EuclideanSpace ℝ (Fin n))) \ Wg) := fun y hy => by
      rw [← closure_union, Set.union_sdiff_cancel hWU]
      exact hy
    rcases hcl hxU with h1 | h1
    · exact h1
    · exact absurd ⟨h1, hxΦ⟩ hxK₂
  refine ⟨fun x => η x * Φ x, hη.mul hΦ, hηc.mul_right, hT2, hT3, fun x _ hxW => ?_,
    fun x hxU hxW => ?_⟩
  · have hev : (fun x => η x * Φ x) =ᶠ[𝓝 x] Φ := by
      filter_upwards [hWo.mem_nhds hxW] with y hy
      exact hT2 y (subset_closure hy)
    unfold gradient
    rw [hev.fderiv_eq]
  · have hev : (fun x => η x * Φ x) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      by_cases hxΦ : x ∈ tsupport Φ
      · have hxcl : x ∉ closure Wg := fun hc =>
          hxW (section5UH_closure_gap_mem a Q ε R h hh _ hgraph hc hxU (hΦR x hxΦ))
        filter_upwards [U.isOpen.mem_nhds hxU, isClosed_closure.isOpen_compl.mem_nhds hxcl]
          with y hyU hyW
        by_contra hne
        exact hyW (hT3 y (subset_closure hyU) hne).1
      · have h0 : Φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxΦ
        filter_upwards [h0] with y hy
        simp [hy]
    unfold gradient
    rw [hev.fderiv_eq, fderiv_const_apply, map_zero]

end Test

end PaperFormalization.Internal

end
