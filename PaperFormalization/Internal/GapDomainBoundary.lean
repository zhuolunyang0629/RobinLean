module

public import PaperFormalization.Internal.GapDomain
public import PaperFormalization.Internal.GapDomainRadialCharts
import Mathlib.Tactic.Linarith

/-!
# The full-gap Lipschitz boundary and shared domain existential

Combine the interior graph-face charts with radial wall charts and the two
corner charts. Wall values always refer to Lipschitz extensions of the source
graphs from the open horizontal ball. No value of the original graphs on the
sphere is used.
-/

set_option autoImplicit false

public section

open scoped NNReal
open PaperFormalization.Section3
namespace PaperFormalization.Internal

/-- Wall and corner charts for the source graphs use only limiting extension values. -/
theorem section3_gap_chart_of_horizontal_wall {n : ℕ} {R c₁ c₂ ε : ℝ}
    (hR : 0 < R) (hc₁ : 0 ≤ c₁) (hε : 0 < ε) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hg : section3_graph_geometry R c₁ c₂ h)
    (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ frontier (section3GapSet Set.univ a Q ε R h 0 R))
    (hxR : ‖(Q (x - a)).fst‖ = R) :
    ∃ r : ℝ, 0 < r ∧
      ∃ Q' : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
        φ 0 = 0 ∧ ∃ K : ℝ≥0, LipschitzOnWith K φ (Metric.ball 0 r) ∧
          ∀ y t, ‖y‖ < r → |t| < r →
            (x + Q'.symm (WithLp.toLp 2 (y, t)) ∈ section3GapSet Set.univ a Q ε R h 0 R ↔
              φ y < t) := by
  obtain ⟨g, hgext⟩ := section3_graph_lipschitz_extensions hg
  have heq := section3_gap_set_congr_graphs a Q ε R h g (fun i => (hgext i).2)
  have hxg : x ∈ frontier (section3GapSet Set.univ a Q ε R g 0 R) := by rwa [← heq]
  have hcases := section3_gap_frontier_cases a Q ε R g
    (fun i => (hgext i).1.continuous) hxg
  have hy : (Q (x - a)).fst ∈ Metric.closedBall 0 R := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hxR] using (le_refl R)
  have hsep := (section3_graph_extension_closed_bounds (ε := ε) hR hc₁ hg g
    (fun i => (hgext i).1.continuous) (fun i => (hgext i).2) hy).2
  rcases lt_or_eq_of_le hcases.2.2.1 with ht | ht
  · by_cases hb : -ε / 2 + g 1 (Q (x - a)).fst < (Q (x - a)).snd
    · obtain ⟨r, hr, Q', haxis, φ, hφ, K, hφL, hchart⟩ :=
        section3_gap_wall_radial_chart a Q ε R hR g (fun i => (hgext i).1.continuous)
          x hxR hb ht
      exact ⟨r, hr, Q', φ, hφ, K, hφL, by simpa only [heq] using hchart⟩
    · obtain ⟨r, hr, Q', φ, hφ, K, hφL, hchart⟩ :=
        section3_gap_wall_lower_chart a Q ε R hR g _ (hgext 0).1.continuous
          (hgext 1).1 x hxR hcases.2.1 ht
      exact ⟨r, hr, Q', φ, hφ, K, hφL, by simpa only [heq] using hchart⟩
  · have hb : -ε / 2 + g 1 (Q (x - a)).fst < (Q (x - a)).snd := by
      linarith only [hsep, ht, hε]
    obtain ⟨r, hr, Q', φ, hφ, K, hφL, hchart⟩ :=
      section3_gap_wall_upper_chart a Q ε R hR g _ (hgext 0).1
        (hgext 1).1.continuous x hxR hb ht.le
    exact ⟨r, hr, Q', φ, hφ, K, hφL, by simpa only [heq] using hchart⟩

/-- The open full gap has a Lipschitz boundary, including both corner families. -/
theorem section3_gap_has_lipschitz_boundary {n : ℕ} {R c₁ c₂ ε : ℝ}
    (hR : 0 < R) (hc₁ : 0 ≤ c₁) (hε : 0 < ε) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hg : section3_graph_geometry R c₁ c₂ h) :
    Geometry.has_lipschitz_boundary
      (⟨section3GapSet Set.univ a Q ε R h 0 R,
        section3_gap_set_isOpen a Q ε R h (fun i => (hg.1 i).2.2.continuousOn)⟩ :
          TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) := by
  intro x hx
  by_cases hxi : ‖(Q (x - a)).fst‖ < R
  · exact section3_gap_chart_of_horizontal_interior hc₁ hε a Q h hg x hx hxi
  · have hxR : ‖(Q (x - a)).fst‖ = R := by
      obtain ⟨g, hgext⟩ := section3_graph_lipschitz_extensions hg
      have heq := section3_gap_set_congr_graphs a Q ε R h g (fun i => (hgext i).2)
      have hxg : x ∈ frontier (section3GapSet Set.univ a Q ε R g 0 R) := by rwa [← heq]
      have hbound := (section3_gap_frontier_cases a Q ε R g
        (fun i => (hgext i).1.continuous) hxg).1
      exact le_antisymm hbound (not_lt.mp hxi)
    exact section3_gap_chart_of_horizontal_wall hR hc₁ hε a Q h hg x hx hxR

/-- The exact shared full-gap domain existential from Sections 3 and 4. -/
theorem section3_gap_domain_exists (n : ℕ) (hn : 2 ≤ n) (R c₁ c₂ ε : ℝ)
    (hR : 0 < R) (hc₁ : 0 < c₁) (hε : 0 < ε)
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hg : section3_graph_geometry R c₁ c₂ h) :
    ∃ W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)),
      (W : Set _) = section3GapSet Set.univ a Q ε R h 0 R ∧
      Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))) ∧
      Geometry.has_lipschitz_boundary W := by
  refine ⟨⟨_, section3_gap_set_isOpen a Q ε R h (fun i => (hg.1 i).2.2.continuousOn)⟩,
    rfl, ?_, section3_gap_has_lipschitz_boundary hR hc₁.le hε a Q h hg⟩
  exact section3_gap_set_isBounded a Q ε R (max c₂ 0) h
    (fun i y hy => (section3_graph_sup_bounds hg i hy).1)

end PaperFormalization.Internal
