module

public import PaperFormalization.Internal.Section7MainGeoRChart
public import PaperFormalization.Internal.Section7MainStatementsGeo

/-! # The ball-regularity statement: regularity of balls

`t7_ball_regularity_statement`: a ball `B(c, ρ)` in `ℝⁿ` (`n ≥ 2`) has a `C^{1,1}` boundary, a `C^{2,σ}` graph chart
at every boundary point (the `hB_c2σ` format of Lemmas 5.5/5.6), and every graph datum equal to the lower cap
`ρ − √(ρ² − ‖y‖²)` on `B(0, R₀)`, `R₀ < ρ`, has finite `C^{2,σ}` norm. -/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The ball-regularity statement. -/
theorem section7_t7_ball_regularity : t7_ball_regularity_statement := by
  intro n hn σ _ hσ1 c ρ hρ
  have hch := fun x (hx : x ∈ frontier (Metric.ball c ρ)) =>
    section7_geoR_chart (by omega) hσ1.le c hρ x hx
  exact ⟨section7_geoR_c11_of_charts σ _ hch, hch, fun R₀ _ hR₀ρ q hq =>
    section7_geoR_c2HolderNorm_lt_top hR₀ρ hσ1.le (section7_geoR_cap_contDiffOn hρ) q hq⟩

end PaperFormalization.Internal

end
