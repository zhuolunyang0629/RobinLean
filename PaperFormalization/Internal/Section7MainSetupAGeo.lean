module

public import PaperFormalization.Internal.Section7MainSetupAStatements

/-! # Theorem 1.2, setup core: uniform geometry

the unit-configuration geometry gives `∃ M c₁ c₂` only after `∀ Q h`; Lemmas 5.5/5.6 need `M`, `c₁` before. Transfer: fix one frame `Q₀` and
graphs `h₀` (the unit-configuration geometry), take their `M`, `c₁`; any other graphs `h` with `t7_graphs` agree with `h₀` on `ball 0 (1/2)`,
and the `C^{2,σ}` norm and the quadratic lower bound only see the ball. -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal

open PaperFormalization PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

/-- The `C^{2,σ}` graph norm depends only on the values on the ball. -/
theorem section7_setupA_c2norm_congr {d : ℕ} {R : ℝ} (σ : ℝ≥0) (h h' : Section4.section4C2Graph d R)
    (heq : ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, h.val t = h'.val t) :
    Section4.section4C2HolderNorm σ h = Section4.section4C2HolderNorm σ h' := by
  have e1 : Set.EqOn h.val h'.val (Metric.ball 0 R) := heq
  have e2 : Set.EqOn (fderiv ℝ h.val) (fderiv ℝ h'.val) (Metric.ball 0 R) := fun t ht =>
    Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds ht) e1)
  have e3 : Set.EqOn (fderiv ℝ (fderiv ℝ h.val)) (fderiv ℝ (fderiv ℝ h'.val)) (Metric.ball 0 R) := fun t ht =>
    Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds ht) e2)
  have s1 : Section3.section3SupNorm (Metric.ball 0 R) h.val = Section3.section3SupNorm (Metric.ball 0 R) h'.val := by
    unfold Section3.section3SupNorm; exact iSup_congr fun x => by rw [e1 x.2]
  have s2 : Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ h.val) =
      Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ h'.val) := by
    unfold Section3.section3SupNorm; exact iSup_congr fun x => by rw [e2 x.2]
  have s3 : Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ (fderiv ℝ h.val)) =
      Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ (fderiv ℝ h'.val)) := by
    unfold Section3.section3SupNorm; exact iSup_congr fun x => by rw [e3 x.2]
  have s4 : Section3.section3HolderSeminorm σ (Metric.ball 0 R) (fderiv ℝ (fderiv ℝ h.val)) =
      Section3.section3HolderSeminorm σ (Metric.ball 0 R) (fderiv ℝ (fderiv ℝ h'.val)) := by
    unfold Section3.section3HolderSeminorm
    congr 1
    funext x
    exact e3 x.2
  unfold Section4.section4C2HolderNorm
  rw [s1, s2, s3, s4]

theorem section7_t7_setupA_geo : t7_setupA_geo_of_geometry_statement := by
  intro hGEO n hn σ hσ hσ_lt
  have hS := (hGEO n hn).2.2.2.2.2.2.2.2.2 σ hσ hσ_lt (1 / 2) (by norm_num) (by norm_num)
  refine (hGEO n hn).1.elim fun Q₀ hQ₀ => ?_
  refine hS.2.1.elim fun h₀ hh₀ => ?_
  have h0c := hS.2.2 Q₀ h₀ hQ₀ hh₀
  refine h0c.elim fun M₀ h0c => ?_
  refine h0c.elim fun c₁₀ h0c => ?_
  refine h0c.elim fun c₂₀ h0c => ?_
  refine ⟨M₀, c₁₀, h0c.1, h0c.2.2.1, ?_⟩
  intro Q h hQ hh
  have hc := hS.2.2 Q h hQ hh
  refine hc.elim fun M' hc => ?_
  refine hc.elim fun c₁' hc => ?_
  refine hc.elim fun c₂' hc => ?_
  have heq : ∀ i, ∀ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 / 2), (h i).val t = (h₀ i).val t :=
    fun i t ht => (hh i t ht).trans (hh₀ i t ht).symm
  refine ⟨c₂', hc.2.1, ⟨hc.2.2.2.1.1, fun y hy => ?_, hc.2.2.2.1.2.2⟩, fun i => ?_⟩
  · show c₁₀ * ‖y‖ ^ 2 ≤ (h 0).val y - (h 1).val y
    rw [heq 0 y hy, heq 1 y hy]
    exact h0c.2.2.2.1.2.1 y hy
  · rw [section7_setupA_c2norm_congr σ (h i) (h₀ i) (heq i)]
    exact h0c.2.2.2.2.1 i

end PaperFormalization.Internal

end
