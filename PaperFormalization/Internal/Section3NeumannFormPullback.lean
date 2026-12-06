module

public import PaperFormalization.Frozen.H1Subspace
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Scale
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Internal.Section4FlatteningTransport
public import PaperFormalization.Internal.Section3LocalChart
public import PaperFormalization.Internal.Section3LocalChartMaps
public import PaperFormalization.Internal.WeakGradientComp
public import PaperFormalization.Internal.H1Restriction
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! Section 3 Neumann form: the pulled-back function `w = u ∘ Ψ` is H¹ on the base slab with
gradient `(DΨ)* (∇u ∘ Ψ)` (local chart and `has_weak_gradient_on_comp_diffeo`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section3

/-- Pulling an H¹ pair back by a C¹ bijection `Ψ : P → G` with a C¹ inverse,
both derivatives bounded, `G ⊆ W` open. -/
theorem section3_neumann_form_pullback_generic {n : ℕ}
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (u : ↥(Sobolev.h1_subspace W))
    (G P : Set (EuclideanSpace ℝ (Fin n))) (hG : IsOpen G)
    (hGW : G ⊆ (W : Set (EuclideanSpace ℝ (Fin n))))
    (Ψ Ψinv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hbij : Set.BijOn Ψ P G) (hΨ : ContDiffOn ℝ 1 Ψ P) (hΨinv : ContDiffOn ℝ 1 Ψinv G)
    (hleft : ∀ z ∈ P, Ψinv (Ψ z) = z) (hright : ∀ x ∈ G, Ψ (Ψinv x) = x)
    (L : ℝ) (hL : ∀ z ∈ P, ‖fderiv ℝ Ψ z‖ ≤ L)
    (hLinv : ∀ x ∈ G, ‖fderiv ℝ Ψinv x‖ ≤ L) :
    ∀ Pₒ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)),
      (Pₒ : Set (EuclideanSpace ℝ (Fin n))) = P →
      Sobolev.has_weak_gradient_on Pₒ (fun z => u.val.fst (Ψ z))
        (fun z => ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) (u.val.snd (Ψ z))) ∧
      MemLp (fun z => u.val.fst (Ψ z)) 2 (volume.restrict P) ∧
      MemLp (fun z => ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) (u.val.snd (Ψ z))) 2
        (volume.restrict P) := by
  intro Pₒ hPₒ
  subst hPₒ
  let Go : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨G, hG⟩
  have hsub : Go ≤ W := hGW
  have hwg : Sobolev.has_weak_gradient_on Go u.val.fst u.val.snd :=
    has_weak_gradient_on_mono (show Sobolev.has_weak_gradient_on W u.val.fst u.val.snd from
      u.property) hsub
  have hf : MemLp u.val.fst 2 (volume.restrict (Go : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp u.val.fst).mono_measure (Measure.restrict_mono hGW le_rfl)
  have hg' : MemLp u.val.snd 2 (volume.restrict (Go : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp u.val.snd).mono_measure (Measure.restrict_mono hGW le_rfl)
  have hmapsinv : Set.MapsTo Ψinv (Go : Set (EuclideanSpace ℝ (Fin n))) Pₒ := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hx
    rw [hleft z hz]
    exact hz
  obtain ⟨h1, h2, h3⟩ := has_weak_gradient_on_comp_diffeo Go Pₒ Ψ Ψinv hbij.mapsTo hmapsinv
    hleft hright hΨ hΨinv L hL hLinv u.val.fst u.val.snd hf hg' hwg
  exact ⟨h3, h1, h2⟩

/-- The gap patch is inside the gap. -/
theorem section3_neumann_form_gap_subset {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (ε R : ℝ) (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) :
    section3GapSet Set.univ a Q ε R h ξ s ⊆ section3GapSet Set.univ a Q ε R h 0 R := by
  intro x hx
  simp only [section3GapSet, Set.mem_ofPred_eq, Set.mem_univ, true_and, sub_zero] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.1⟩

/-- The pulled-back function `w = u ∘ Ψ` is H¹ on the base slab with gradient
`(DΨ)* (∇u ∘ Ψ)`. -/
theorem section3_neumann_form_h1 {n : ℕ} (hn : 2 ≤ n) {R c₁ c₂ : ℝ} (hR : 0 < R)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {ε : ℝ} (hε : 0 < ε)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (hg : section3_graph_geometry R c₁ c₂ h)
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))) = section3GapSet Set.univ a Q ε R h 0 R)
    (u : ↥(Sobolev.h1_subspace W))
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) (hξ : ξ ∈ Metric.ball 0 R)
    (hlegal : ‖ξ‖ + 2 * section3Scale ε ξ ≤ R) :
    let r := section3Scale ε ξ
    let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      Q.symm (WithLp.toLp 2 (ξ + r • (Q z).fst, (ε / r) * (Q z).snd))
    let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      section4FlatteningMap ε (h 0) (h 1) a Q (T z)
    let P : Set (EuclideanSpace ℝ (Fin n)) := {z | ‖(Q z).fst‖ < 2 ∧ |(Q z).snd| < r}
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z => u.val.fst (Ψ z)
    let Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
      ContinuousLinearMap.adjoint (fderiv ℝ Ψ z) (u.val.snd (Ψ z))
    ∀ Pₒ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)),
      (Pₒ : Set (EuclideanSpace ℝ (Fin n))) = P →
      Sobolev.has_weak_gradient_on Pₒ w Dw ∧
      MemLp w 2 (volume.restrict P) ∧ MemLp Dw 2 (volume.restrict P) := by
  intro r T Ψ P w Dw
  obtain ⟨κ, K, hκ, hκK, hL1⟩ := section3_local_chart n hn R c₁ c₂ hR hc₁ hc₂
  obtain ⟨hbij, hcd, hD, -, -, Ψinv, hicd, hleft, hright, hDinv, -⟩ :=
    hL1 ε h a Q ξ hε hg hξ hlegal
  have hG : IsOpen (section3GapSet Set.univ a Q ε R h ξ (2 * r)) :=
    section3LocalChart_gap_isOpen a Q ε R h (fun i => (hg.1 i).2.2.continuousOn) ξ _
  have hGW : section3GapSet Set.univ a Q ε R h ξ (2 * r) ⊆ (W : Set (EuclideanSpace ℝ (Fin n))) :=
    hW ▸ section3_neumann_form_gap_subset a Q ε R h ξ _
  exact section3_neumann_form_pullback_generic W u _ P hG hGW Ψ Ψinv (hbij 2 two_pos le_rfl)
    hcd hicd hleft hright (max (K * r) (K / r)) (fun z hz => (hD z hz).trans (le_max_left _ _))
    (fun x hx => (hDinv x hx).trans (le_max_right _ _))



open PaperFormalization.Section3

end PaperFormalization.Internal
