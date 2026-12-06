module

public import PaperFormalization.Internal.Section5UHStatementsT1A5
public import PaperFormalization.Internal.Section5UHLocalTraceMulTrace
public import PaperFormalization.Internal.Section5UHLocalTraceCutoff
public import PaperFormalization.Internal.Section2RegTraceRepresentative

/-! # Lemma 5.5: local identification of the boundary trace

A smooth cutoff `χ` equal to `1` on `Γ` reduces the local statement to the global continuous-representative
theorem applied to `χ u` and `χ v`. -/

set_option autoImplicit false

open MeasureTheory
open PaperFormalization.Sobolev
open scoped ContDiff

public section

namespace PaperFormalization.Internal

theorem section5_local_trace_continuous : local_trace_continuous_statement := by
  intro n hn W hb hl Γ u v hΓc hΓf hO hvu
  refine hO.elim fun O hO' => ?_
  have hΓk : IsCompact Γ :=
    hb.isCompact_closure.of_isClosed_subset hΓc (hΓf.trans frontier_subset_closure)
  refine (section5UH_exists_cutoff_near_compact hΓk hO'.1 hO'.2.1).elim fun χ hχ => ?_
  refine (section5UH_exists_h1_mul_clm (W := W) hχ.1 hχ.2.1).elim fun M hM => ?_
  have hcont : ContinuousOn (fun x => χ x * v x) (closure (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    section5UH_continuousOn_cutoff_mul hχ.1.continuous hO'.1 hχ.2.2.1 hO'.2.2
  have hvu' : (fun x => χ x * v x) =ᵐ[volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))]
      ((M u).val.fst : EuclideanSpace ℝ (Fin n) → ℝ) := by
    filter_upwards [hM u, hvu] with x h1 h2
    rw [h1, h2]
  have hglob := section2_trace_continuous_representative n hn W hb hl (M u) _ hcont hvu'
  have hmul := section5UH_boundary_trace_mul_cutoff hn hb hl hχ.1 hχ.2.1 M hM u
  have hmono : ((Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict Γ)
      ≤ (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (frontier (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    Measure.restrict_mono_set _ hΓf
  filter_upwards [ae_mono hmono (hmul.symm.trans hglob), ae_restrict_mem hΓk.measurableSet]
    with x hx hxΓ
  rw [hχ.2.2.2 x hxΓ] at hx
  simpa using hx

end PaperFormalization.Internal
