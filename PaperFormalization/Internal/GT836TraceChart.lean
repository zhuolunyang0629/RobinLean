module

public import PaperFormalization.Internal.GT836TraceChartStatement
public import PaperFormalization.Internal.GT836TraceChartApprox
public import PaperFormalization.Internal.TraceContDiffOne

/-! # Trace through a chart (`gt836_trace_chart_statement`)

The pulled-back traces of the approximants are the traces of the pullbacks (`C¹` trace
characterization); both sides converge in `L²` of the boundary portion (trace continuity and the
Hausdorff-measure transport bound), so the limits agree `𝓗^{n-1}`-a.e. on `T'`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace PaperFormalization.Internal

open PaperFormalization.Sobolev GT836TraceChart in
/-- Exactly `gt836_trace_chart_statement`. -/
theorem gt836_trace_chart : GT836TraceChart.gt836_trace_chart_statement := by
  intro n hn W W' hWb hWL hW'b hW'L Φ Φinv O' T' L hO' hclO' hL hΦ hΦL hleft hLip hmaps hT'
    hT'maps u U hU
  obtain ⟨f, w, g, V, hf, hw, hg, hgf, hV, hwlim, hVlim⟩ :=
    approx hWb hWL hW'b hO' hclO' hL hΦ hΦL hleft hLip hmaps u U hU
  obtain ⟨S, hS⟩ : ∃ S : Set (E n), S = frontier (W' : Set (E n)) ∩
      (closure (W' : Set (E n)) ∩ Φ ⁻¹' frontier (W : Set (E n))) := ⟨_, rfl⟩
  have hSm : MeasurableSet S := by
    rw [hS]
    exact (isClosed_frontier.inter
      ((hΦ.continuousOn.mono hclO').preimage_isClosed_of_isClosed isClosed_closure
        isClosed_frontier)).measurableSet
  have hSO : S ⊆ O' := fun x hx => hclO' (hS ▸ hx).2.1
  have hT'S : T' ⊆ S := fun x hx => hS ▸ ⟨hT' hx, frontier_subset_closure (hT' hx), hT'maps hx⟩
  have hΦS : AEMeasurable Φ ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict S) :=
    (hΦ.continuousOn.mono hSO).aemeasurable hSm
  have hmapB := map_restrict_le (n - 1) hSm hΦS (R := frontier (W : Set (E n)))
    (fun x hx => (hS ▸ hx).2.2) (fun x hx => hleft x (hSO hx)) (hLip.mono (Set.image_mono hSO))
  have hacB := Measure.absolutelyContinuous_of_le_smul hmapB
  have hνσ' : (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict S ≤
      (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
        (frontier (W' : Set (E n))) := Measure.restrict_mono_set _ (fun x hx => (hS ▸ hx).1)
  have hTW := Classical.choose_spec (exists_unique_boundary_trace n hn W hWb hWL).exists
  have hTW' := Classical.choose_spec (exists_unique_boundary_trace n hn W' hW'b hW'L).exists
  have hkey := ae_eq_comp_of_tendsto hνσ' hΦS hmapB
    (((Section2.boundary_trace n hn W' hW'b hW'L).continuous.tendsto U).comp hVlim)
    (((Section2.boundary_trace n hn W hWb hWL).continuous.tendsto u).comp hwlim)
    (fun k => by
      have htrV : (Section2.boundary_trace n hn W' hW'b hW'L (V k) : E n → ℝ) =ᵐ[
          (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
            (frontier (W' : Set (E n)))] g k :=
        boundary_trace_ae_eq_of_contDiff_one hW'b hW'L _ hTW' (hg k).1 (hg k).2 (V k) (hV k)
      have htrw : (Section2.boundary_trace n hn W hWb hWL (w k) : E n → ℝ) =ᵐ[
          (Measure.euclideanHausdorffMeasure (n - 1) : Measure (E n)).restrict
            (frontier (W : Set (E n)))] f k :=
        hTW (f k) (hf k).1 (hf k).2 (w k) (hw k)
      filter_upwards [htrV.filter_mono (ae_mono hνσ'), ae_eq_comp' hΦS htrw hacB,
        ae_restrict_mem hSm] with x h3 h4 hx
      have h4' : (Section2.boundary_trace n hn W hWb hWL (w k) : E n → ℝ) (Φ x) = f k (Φ x) := h4
      simp only [Function.comp_apply]
      rw [h3, h4', hgf k x (hS ▸ hx).2.1])
  exact hkey.filter_mono (ae_mono (Measure.restrict_mono_set _ hT'S))

end PaperFormalization.Internal

end
