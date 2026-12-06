module

public import PaperFormalization.Internal.Section2FixedShapeStatement
public import PaperFormalization.Internal.Section2FixedShapeChart
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # G05: fixed-shape `C¹,β` character (`section2_fixed_shape_character`)

The frontier of a bounded open set is compact; the chart of `section2_has_c1beta_boundary` at each
frontier point `x₀` (radius `r`, Hölder constant `C₀`) recentres at every frontier point of
`B(x₀, r / 2)` on every radius `ρ ≤ r / 2` (`section2_fixed_shape_recentre`); a finite subcover gives the
uniform radius (minimum) and bound (maximum) of the frozen `section2_c1beta_boundary_character`. -/

set_option autoImplicit false

public section

open Filter
open scoped NNReal ENNReal ContDiff Topology BigOperators

namespace PaperFormalization.Internal

open PaperFormalization.Section2

/-- Compact uniformisation: local radii and bounds that are valid on a neighbourhood become uniform on
a compact set (finite subcover; minimum radius, maximum bound). -/
theorem section2_fixed_shape_uniform {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hK : IsCompact K) (P : X → ℝ → ℝ → Prop)
    (hmono : ∀ x ρ A A', A ≤ A' → P x ρ A → P x ρ A')
    (hloc : ∀ x ∈ K, ∃ R : ℝ, 0 < R ∧ ∃ A : ℝ,
      ∀ x' ∈ K, dist x' x < R → ∀ ρ : ℝ, 0 < ρ → ρ ≤ R → P x' ρ A) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : ℝ, ∀ x ∈ K, P x ρ A := by
  choose R hR A hA using hloc
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => Metric.ball x (R x hx))
    (fun x hx => Metric.ball_mem_nhds x (hR x hx))
  rcases t.eq_empty_or_nonempty with hte | hne
  · refine ⟨1, one_pos, 0, fun x hx => ?_⟩
    have := ht hx
    simp [hte] at this
  obtain ⟨i₀, -, hmin⟩ := t.exists_min_image (fun i : K => R i.1 i.2) hne
  obtain ⟨i₁, -, hmax⟩ := t.exists_max_image (fun i : K => A i.1 i.2) hne
  refine ⟨R i₀.1 i₀.2, hR _ _, A i₁.1 i₁.2, fun x hx => ?_⟩
  have hx' := ht hx
  simp only [Set.mem_iUnion] at hx'
  obtain ⟨i, hi, hxi⟩ := hx'
  exact hmono _ _ _ _ (hmax i hi)
    (hA i.1 i.2 x hx (Metric.mem_ball.1 hxi) _ (hR _ _) (hmin i hi))

/-- G05: a bounded open set with `C¹,β` boundary has a uniform `C¹,β` boundary character. -/
theorem section2_fixed_shape_character : section2_fixed_shape_character_statement := by
  intro n β B hBb hB
  have hK : IsCompact (frontier (B : Set (EuclideanSpace ℝ (Fin n)))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hBb.closure.subset frontier_subset_closure)
  obtain ⟨ρ, hρ, A, hA⟩ := section2_fixed_shape_uniform hK (fun x ρ A =>
    ∃ Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
        f 0 = 0 ∧ ContDiffOn ℝ 1 f (Metric.ball 0 ρ) ∧
        (Section3.section3SupNorm (Metric.ball 0 ρ) f +
          Section3.section3SupNorm (Metric.ball 0 ρ) (fderiv ℝ f) +
          Section3.section3HolderSeminorm β (Metric.ball 0 ρ) (fderiv ℝ f) ≤
            ENNReal.ofReal A) ∧
        ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), ‖y‖ < ρ → |t| < ρ →
          (x + Q.symm (WithLp.toLp 2 (y, t)) ∈ (B : Set (EuclideanSpace ℝ (Fin n))) ↔ f y < t))
    (fun x ρ A A' hAA' ⟨Q, f, h0, hC, hb, hg⟩ =>
      ⟨Q, f, h0, hC, hb.trans (ENNReal.ofReal_le_ofReal hAA'), hg⟩)
    (by
      intro x hx
      obtain ⟨r, hr, Q, f, hf0, hfC, ⟨C₀, hC₀⟩, hchart⟩ := hB x hx
      refine ⟨r / 2, by positivity, 2 * ((‖fderiv ℝ f 0‖ + C₀ * r ^ (β : ℝ)) * r) +
        (‖fderiv ℝ f 0‖ + C₀ * r ^ (β : ℝ)) + C₀, fun x' hx' hd ρ hρ hρr => ?_⟩
      exact ⟨Q, section2_fixed_shape_recentre β B x Q hf0 hfC hC₀ hchart x' hx' hd ρ hρ hρr⟩)
  refine ⟨ρ, max A 0 + 1, hρ, by linarith [le_max_right A 0], fun x hx => ?_⟩
  obtain ⟨Q, f, hf0, hfC, hb, hg⟩ := hA x hx
  exact ⟨Q, f, hf0, hfC, hb.trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left A 0])), hg⟩

end PaperFormalization.Internal

end
