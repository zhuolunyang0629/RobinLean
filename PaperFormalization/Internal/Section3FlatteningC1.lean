module

public import PaperFormalization.Internal.Section3FlatteningC1Statement
public import PaperFormalization.Internal.Section3FlatteningC1Regularity
public import PaperFormalization.Internal.Section3FlatteningC1Determinants
public import PaperFormalization.Internal.Section3FlatteningC1BoundsForward
public import PaperFormalization.Internal.Section3FlatteningC1BoundsInverse


set_option autoImplicit false

@[expose] public section

namespace PaperFormalization.Internal

/-- The C¹ field of the frozen Section 3 geometry, for the two graph functions. -/
theorem section3_flattening_c1_graph_contDiffOn {R c₁ c₂ : ℝ} {d : ℕ}
    (h₀ h₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair h₀ h₁)) :
    ContDiffOn ℝ 1 h₀ (Metric.ball 0 R) ∧ ContDiffOn ℝ 1 h₁ (Metric.ball 0 R) := by
  have h0 := (hgeom.1 0).2.2
  have h1 := (hgeom.1 1).2.2
  simp only [section4FlatteningPair_zero] at h0
  simp only [section4FlatteningPair_one] at h1
  exact ⟨h0, h1⟩

theorem section3_flattening_c1 : section3_flattening_c1_statement := by
  intro n hn ε R c₁ c₂ hε hR hc₁ hc₂ h₀ h₁ hgeom a Q
  obtain ⟨h₀C1, h₁C1⟩ := section3_flattening_c1_graph_contDiffOn h₀ h₁ hgeom
  refine ⟨section3C1FlatteningMap_contDiffOn h₀ h₁ h₀C1 h₁C1 a Q,
    section3C1FlatteningInv_contDiffOn hε hc₁ h₀ h₁ h₀C1 h₁C1 hgeom a Q,
    fun y hy => section3C1FlatteningMap_fderiv hε hc₁ h₀ h₁ h₀C1 h₁C1 hgeom a Q hy,
    fun x hx => section3C1FlatteningInv_fderiv hε hc₁ h₀ h₁ h₀C1 h₁C1 hgeom a Q hx,
    fun y hy => section3C1FlatteningMap_det hε hc₁ h₀ h₁ h₀C1 h₁C1 hgeom a Q hy,
    fun x hx => section3C1FlatteningInv_det hε hc₁ h₀ h₁ h₀C1 h₁C1 hgeom a Q hx,
    fun y hy => section3C1FlatteningMap_fderiv_norm_le hε hR hc₁ hc₂ h₀ h₁ h₀C1 h₁C1
      hgeom a Q hy,
    fun x hx => section3C1FlatteningInv_fderiv_norm_le hε hR hc₁ hc₂ h₀ h₁ h₀C1 h₁C1
      hgeom a Q hx⟩

end PaperFormalization.Internal

end
