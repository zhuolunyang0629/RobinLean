module

public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Frozen.Section3SupNorm
public import PaperFormalization.Frozen.Section3HolderSeminorm

/-! # The ruled C²,σ sum norm -/

set_option autoImplicit false

@[expose] public section

open scoped NNReal ENNReal

namespace PaperFormalization.Section4

noncomputable def section4C2HolderNorm {d : ℕ} {R : ℝ}
    (σ : ℝ≥0) (h : section4C2Graph d R) : ℝ≥0∞ :=
  Section3.section3SupNorm (Metric.ball 0 R) h.val +
  Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ h.val) +
  Section3.section3SupNorm (Metric.ball 0 R) (fderiv ℝ (fderiv ℝ h.val)) +
  Section3.section3HolderSeminorm σ (Metric.ball 0 R) (fderiv ℝ (fderiv ℝ h.val))

end PaperFormalization.Section4

end
