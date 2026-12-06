module

public import PaperFormalization.Internal.Section2MatrixHolderDefs
public import PaperFormalization.Frozen.Section2BoundaryTrace
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm
import PaperFormalization.Internal.Section2MatrixHolderCollar
import PaperFormalization.Internal.Section2MatrixHolderShape
import PaperFormalization.Internal.Section2CollarShapes
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # GT 8.36 route: the matrix local Hölder estimate (`section2_matrix_local_holder_statement`)

Assembly: the collar shapes, the Caccioppoli start (`L²`), the exponent iteration
(`section2_matrix_holder_iterate`: localisation + the fixed-shape Dong–Li estimate at `p_{j+1}` on the translated collar), a final
localisation at `p = n/(1-β)` and the Morrey step on the collar. Conditional on the Dong–Li estimate and the Morrey estimate (taken as premises). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- The matrix local Hölder estimate (`section2_matrix_local_holder_statement`), conditional on the Dong–Li and Morrey estimates. -/
theorem section2_matrix_local_holder :

  dongli_thm26_identity_statement → section2_evans_morrey_statement →
  ∀ (n : ℕ) (hn : 2 ≤ n) (β : ℝ≥0), 0 < β → β < 1 →
  ∀ (B : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),
  Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin n))) →
  IsConnected (B : Set (EuclideanSpace ℝ (Fin n))) →
  Section2.section2_has_c1beta_boundary β B →
  ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (r : ℝ), 0 < r → r ≤ r₀ →
  ∃ C : ℝ, 0 < C ∧
  ∀ (c x₀ : EuclideanSpace ℝ (Fin n)) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hWb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))))
    (hWL : Geometry.has_lipschitz_boundary W),
  let D : Set (EuclideanSpace ℝ (Fin n)) := (fun x => x + c) '' (B : Set (EuclideanSpace ℝ (Fin n)))
  let σD := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
    (frontier D ∩ Metric.ball x₀ (4 * r))
  x₀ ∈ frontier D →
  (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x₀ (4 * r) = Metric.ball x₀ (4 * r) \ closure D →
  ∀ (u : ↥(Sobolev.h1_subspace W)) (q : EuclideanSpace ℝ (Fin n) → ℝ) (Ku Kq : ℝ), 0 ≤ Ku → 0 ≤ Kq →
  eLpNorm (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∞
    (volume.restrict ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x₀ (4 * r))) ≤ ENNReal.ofReal Ku →
  AEStronglyMeasurable q σD →
  (∀ᵐ x ∂σD, |q x| ≤ Kq) →
  (∀ v : ↥(Sobolev.h1_subspace W),
    (v.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      ((W : Set (EuclideanSpace ℝ (Fin n))) \ Metric.closedBall x₀ (3 * r))] 0 →
    (∫ x, inner ℝ (u.val.snd x) (v.val.snd x) ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ x, q x * (Section2.boundary_trace n hn W hWb hWL v : EuclideanSpace ℝ (Fin n) → ℝ) x ∂σD) →
  ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
    v =ᵐ[volume.restrict ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x₀ r)]
      (u.val.fst : EuclideanSpace ℝ (Fin n) → ℝ) ∧
    ContinuousOn v (closure ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x₀ r)) ∧
    Section3.section3SupNorm ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x₀ r) v +
      Section3.section3HolderSeminorm β ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x₀ r) v ≤
        ENNReal.ofReal (C * (Ku + Kq)) := by
  intro hE1 hE2 n hn β hβ hβ1 B hBb _hBc hB
  obtain ⟨r₀, m, Kl, hr₀, hKl, hcov⟩ := section2_collar_shapes n β B hBb hB
  refine ⟨r₀, hr₀, fun r hr hrr₀ => ?_⟩
  have hT := fun l => section2_matrix_holder_collar hE1 hE2 hn hβ hβ1 B (Kl l) hBb hB (hKl l).1
    (hKl l).2.1 (hKl l).2.2.1 (hKl l).2.2.2 hr hrr₀
  choose T hT0 hT using hT
  have hsum : 0 ≤ ∑ l, T l := Finset.sum_nonneg fun i _ => hT0 i
  refine ⟨∑ l, T l + 1, by linarith, ?_⟩
  intro c x₀ W hWb hWL D σD hx₀ hWD u q Ku Kq hKu hKq hu hqm hqK hid
  have hx₀' : x₀ ∈ (fun x => x + c) '' frontier (B : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [← (section2_matrix_holder_translate_sets c _).2]
    exact hx₀
  obtain ⟨y, hy, hyx⟩ := hx₀'
  obtain ⟨l, h1, h2⟩ := hcov y hy
  obtain ⟨v, hv1, hv2, hv3⟩ := hT l c x₀ y hyx h1 h2 W hWb hWL hWD u q Ku Kq hKu hKq hu hqm hqK hid
  refine ⟨v, hv1, hv2, hv3.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hle : T l ≤ ∑ l, T l := Finset.single_le_sum (fun i _ => hT0 i) (Finset.mem_univ l)
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end PaperFormalization.Internal

end
