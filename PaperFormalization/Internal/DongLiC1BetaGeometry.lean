module

public import PaperFormalization.Internal.DongLiC1BetaResidual
public import PaperFormalization.Internal.DongLiC1BetaResidualShift
public import PaperFormalization.Internal.DongLiC1BetaScale

/-! C¹,β geometry for the Dong–Li chart and identity-coefficient assumptions. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff BigOperators
namespace PaperFormalization.Internal

/-- Shrinking the ball-chart radius preserves the Lipschitz-domain predicate. -/
theorem dongli_c1beta_lipschitz_radius {d : ℕ} {M S R : ℝ} {Ω : dongli_O d}
    (h : dongli_lipschitz_domain d M S Ω) (hR : 0 < R) (hRS : R ≤ S) :
    dongli_lipschitz_domain d M R Ω := by
  refine ⟨h.1, hR, ?_⟩
  intro x hx
  exact (h.2.2 x hx).elim fun Q hQ => hQ.elim fun ψ hψ =>
    ⟨Q, ψ, hψ.1, fun z hz => hψ.2 z (Metric.ball_subset_ball hRS hz)⟩

/-- Bounded C¹,β domains satisfy Dong–Li's chart and identity-coefficient assumptions,
with M fixed before the smallness parameter θ. -/
theorem dongli_c1beta_geometry :
    ∀ (d : ℕ), 2 ≤ d → ∀ (β : ℝ≥0), 0 < β → β < 1 →
      ∀ Ω : dongli_O d, Bornology.IsBounded (Ω : Set (dongli_E d)) →
        Section2.section2_has_c1beta_boundary β Ω →
        ∃ M : ℝ, 1 ≤ M ∧ ∀ θ : ℝ, 0 < θ → ∃ R₀ : ℝ,
          dongli_lipschitz_domain d M R₀ Ω ∧ dongli_assumption_identity d M R₀ θ Ω := by
  intro d hd β hβ hβ1 Ω hb hΩ
  have hd1 : 1 ≤ d := by omega
  obtain ⟨M, S, hM, hLip⟩ := dongli_c1beta_lipschitz_domain β Ω hb hΩ
  obtain ⟨K, ρ, hK, hρ, hres⟩ := dongli_c1beta_uniform_residual hd1 β Ω hb hΩ
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let A := K * (4 * M) ^ (1 + (β : ℝ))
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨M, hM, ?_⟩
  intro θ hθ
  obtain ⟨T, hT, hT1, hscale⟩ := dongli_c1beta_scale hd1 β hβ M A (ρ / (4 * M)) θ
    hM hA (div_pos hρ (by positivity)) hθ
  let R := min T S
  have hR : 0 < R := lt_min hT hLip.2.1
  have hRT : R ≤ T := min_le_left _ _
  have hRS : R ≤ S := min_le_right _ _
  refine ⟨R, dongli_c1beta_lipschitz_radius hLip hR hRS, hM, hR, hRT.trans hT1, ?_, ?_⟩
  · intro x hx r hr hrR hball
    exact ⟨Classical.choice (dongli_c1beta_coordinates_exist hd1),
      dongli_c1beta_identity_oscillation d r θ hr hθ.le⟩
  · intro x hx r hr hrR
    have hs := hscale r hr (hrR.trans hRT)
    dsimp only at hs
    obtain ⟨Q, g, hg0, hg⟩ := hres x hx
    have hsmall : 4 * M * r < ρ := by
      have hh := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * M)).mp hs.1
      nlinarith only [hh]
    have hshift := dongli_c1beta_residual_shift Ω x Q g β M K ρ r hM hK hr hg hsmall hs.2.2.1
    dsimp only at hshift
    let δ := A * r ^ (1 + (β : ℝ))
    let o := x + Q.symm (WithLp.toLp 2 (0, δ))
    refine ⟨o, Q, hshift.1, hshift.2.1, hshift.2.2.1,
      dongli_c1beta_identity_oscillation d r θ hr hθ.le,
      hshift.2.2.2.1, hshift.2.2.2.2.1, ?_⟩
    exact hshift.2.2.2.2.2.trans hs.2.2.2.2
end PaperFormalization.Internal

end
