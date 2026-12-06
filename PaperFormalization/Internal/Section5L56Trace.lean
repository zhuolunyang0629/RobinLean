module

public import PaperFormalization.Internal.Section5L56Statements
public import PaperFormalization.Internal.Section5L56Statements2
public import PaperFormalization.Internal.Section5L56Statements4
public import PaperFormalization.Internal.Section5UHInclusionTrace
public import PaperFormalization.Internal.Section5UHGlobalLocalTest
public import Mathlib.MeasureTheory.Measure.Restrict

/-! # Lemma 5.6: face trace

Proof of `section5_l56_face_trace_statement`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal ContDiff Topology

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

namespace PaperFormalization.Internal

theorem section5_l56_face_trace : section5_l56_face_trace_statement := by
  intro n hn Ω D hΩb hΩl hDl hDin hcl ε hε hgv u vM hvMc hvMae R a Q h hhc hfaces
  intro Vminus phase um Tminus i
  have h1 := section5_inclusion_trace_minus n hn Ω D hΩb hΩl hDl hDin hcl ⟨ε, hε, hgv⟩ u vM
    hvMc hvMae i
  have hae := MeasureTheory.ae_restrict_of_ae_restrict_of_subset (hfaces i) h1
  have hmeas := section5UH_graph_measurableSet a Q ε R h hhc i
  have hmem := ae_restrict_mem
    (μ := (Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n)))) hmeas
  filter_upwards [hae, hmem] with x hx hxm
  have hQ : WithLp.toLp 2 ((Q (x - a)).fst, (if i = 0 then ε / 2 else -ε / 2) + h i (Q (x - a)).fst)
      = Q (x - a) := by
    rw [← hxm.2]; rfl
  rw [hQ, LinearIsometryEquiv.symm_apply_apply, add_sub_cancel]
  exact hx.symm

end PaperFormalization.Internal

end
