module

public import PaperFormalization.Frozen.Section2BoundaryTrace
public import Mathlib.Geometry.Euclidean.Volume.Measure
import PaperFormalization.Internal.ShiftedPositivePartHelper
import PaperFormalization.Internal.Section2AdequacyHelpers
import Mathlib.Tactic.Linarith

/-! GT 8.36 route, matrix Hölder estimate, Caccioppoli helper: an a.e. bound `|w| ≤ M` on `W` passes to the boundary trace
(applied to the Caccioppoli test `η²u` itself, so the product rule `T(η²u) = η²Tu` is not needed). -/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization PaperFormalization.Sobolev
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

local notation "𝔼" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝒪" n:arg => TopologicalSpace.Opens (𝔼 n)

/-- Upper half: an a.e. upper bound in `W` passes to the boundary trace. -/
theorem section2_matrix_caccioppoli_trace_le {n : ℕ} (hn : 2 ≤ n) {W : 𝒪 n}
    (hWb : Bornology.IsBounded (W : Set (𝔼 n))) (hWL : Geometry.has_lipschitz_boundary W)
    (w : ↥(Sobolev.h1_subspace W)) (M : ℝ)
    (h : ∀ᵐ x ∂volume.restrict (W : Set (𝔼 n)), (w.val.fst : 𝔼 n → ℝ) x ≤ M) :
    ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (W : Set (𝔼 n))),
      (Section2.boundary_trace n hn W hWb hWL w : 𝔼 n → ℝ) x ≤ M := by
  obtain ⟨z, hz, -⟩ := ShiftedPositivePart.exists_h1_shifted_positive_part_base hWb w M
  have hTz := ShiftedPositivePart.boundary_trace_shifted_positive_part hn hWb hWL w z M hz
  have hz0 : (z.val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict (W : Set (𝔼 n))] (fun _ => (0 : ℝ)) := by
    filter_upwards [hz, h] with x hx hxM
    rw [hx]
    exact max_eq_right (sub_nonpos.mpr hxM)
  have hT0 := Section2Adequacy.boundary_trace_has_characterization n hn W hWb hWL
    (fun _ => (0 : ℝ)) contDiff_const HasCompactSupport.zero z hz0
  filter_upwards [hTz, hT0] with x h1 h2
  rw [h2] at h1
  have h4 : max ((Section2.boundary_trace n hn W hWb hWL w : 𝔼 n → ℝ) x - M) 0 = 0 := h1.symm
  have h3 := le_max_left ((Section2.boundary_trace n hn W hWb hWL w : 𝔼 n → ℝ) x - M) 0
  linarith

/-- An a.e. bound `|w| ≤ M` in `W` passes to the boundary trace. -/
theorem section2_matrix_caccioppoli_trace_abs_le {n : ℕ} (hn : 2 ≤ n) {W : 𝒪 n}
    (hWb : Bornology.IsBounded (W : Set (𝔼 n))) (hWL : Geometry.has_lipschitz_boundary W)
    (w : ↥(Sobolev.h1_subspace W)) (M : ℝ)
    (h : ∀ᵐ x ∂volume.restrict (W : Set (𝔼 n)), |(w.val.fst : 𝔼 n → ℝ) x| ≤ M) :
    ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (𝔼 n)).restrict
        (frontier (W : Set (𝔼 n))),
      |(Section2.boundary_trace n hn W hWb hWL w : 𝔼 n → ℝ) x| ≤ M := by
  have hup := section2_matrix_caccioppoli_trace_le hn hWb hWL w M
    (h.mono fun x hx => (le_abs_self _).trans hx)
  have hneg : ∀ᵐ x ∂volume.restrict (W : Set (𝔼 n)), ((-w).val.fst : 𝔼 n → ℝ) x ≤ M := by
    have hc : ((-w).val.fst : 𝔼 n → ℝ) =ᵐ[volume.restrict (W : Set (𝔼 n))]
        -(w.val.fst : 𝔼 n → ℝ) := Lp.coeFn_neg w.val.fst
    filter_upwards [hc, h] with x hx hxM
    rw [hx, Pi.neg_apply]
    exact (neg_le_abs _).trans hxM
  have hlo := section2_matrix_caccioppoli_trace_le hn hWb hWL (-w) M hneg
  rw [map_neg] at hlo
  filter_upwards [hup, hlo, Lp.coeFn_neg (Section2.boundary_trace n hn W hWb hWL w)] with x h1 h2 h3
  rw [h3, Pi.neg_apply] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

end PaperFormalization.Internal

end
