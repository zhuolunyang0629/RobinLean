module

public import PaperFormalization.Internal.Section3FlatteningC1BoundsForward
public import PaperFormalization.Internal.Section3FlatteningC1BoundsInverse

set_option autoImplicit false
@[expose] public section

namespace PaperFormalization.Internal

theorem section3C1Flattening_fderiv_norm_bounds {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₀ h₁ : Section4FlatteningE (n - 1) → ℝ)
    (h₀C1 : ContDiffOn ℝ 1 h₀ (Metric.ball 0 R))
    (h₁C1 : ContDiffOn ℝ 1 h₁ (Metric.ball 0 R))
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair h₀ h₁))
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ] WithLp 2 (Section4FlatteningE (n - 1) × ℝ)) :
    ∃ L, (∀ y ∈ section4FlatteningY Q ε R,
      ‖fderiv ℝ (section4FlatteningMap ε h₀ h₁ a Q) y‖ ≤ L) ∧
      (∀ x ∈ section4FlatteningW a Q ε R h₀ h₁,
      ‖fderiv ℝ (section4FlatteningInv ε h₀ h₁ a Q) x‖ ≤ L) := by
  let Lf := 2 * (1 + 3 * c₂ + (ε + 2 * c₂ * R ^ 2) / (2 * ε))
  let Li := 4 * (1 + 3 * c₂)
  have hLf : 0 ≤ Lf := by dsimp [Lf]; positivity
  have hLi : 0 ≤ Li := by dsimp [Li]; positivity
  refine ⟨Lf + Li, ?_, ?_⟩
  · intro y hy
    calc
      ‖fderiv ℝ (section4FlatteningMap ε h₀ h₁ a Q) y‖ ≤ Lf := by
        exact section3C1FlatteningMap_fderiv_norm_le hε hR hc₁ hc₂ h₀ h₁
          h₀C1 h₁C1 hgeom a Q hy
      _ ≤ Lf + Li := le_add_of_nonneg_right hLi
  · intro x hx
    calc
      ‖fderiv ℝ (section4FlatteningInv ε h₀ h₁ a Q) x‖ ≤ Li := by
        exact section3C1FlatteningInv_fderiv_norm_le hε hR hc₁ hc₂ h₀ h₁
          h₀C1 h₁C1 hgeom a Q hx
      _ ≤ Lf + Li := le_add_of_nonneg_left hLf

end PaperFormalization.Internal

end
