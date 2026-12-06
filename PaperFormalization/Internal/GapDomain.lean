module

public import PaperFormalization.Internal.GapDomainData
public import PaperFormalization.Internal.GapDomainBasic
public import PaperFormalization.Internal.GapDomainCharts
public import PaperFormalization.Internal.GapDomainFrontier
import Mathlib.Tactic.Linarith

/-!
# Full-gap topology and interior graph-face charts

The frozen graph geometry gives an open bounded full gap and the exact local
Lipschitz graph chart at every frontier point strictly inside the horizontal
ball. The lateral-wall and corner charts, and hence the full boundary theorem,
remain separate obligations.
-/

set_option autoImplicit false

public section
open scoped NNReal
open PaperFormalization.Section3
namespace PaperFormalization.Internal

/-- Every frontier point strictly inside the horizontal ball has the exact orthonormal
chart required by the frozen Lipschitz-boundary definition. -/
theorem section3_gap_chart_of_horizontal_interior {n : ℕ} {R c₁ c₂ ε : ℝ}
    (hc₁ : 0 ≤ c₁) (hε : 0 < ε) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (hg : section3_graph_geometry R c₁ c₂ h)
    (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ frontier (section3GapSet Set.univ a Q ε R h 0 R))
    (hxR : ‖(Q (x - a)).fst‖ < R) :
    ∃ r : ℝ, 0 < r ∧
      ∃ Q' : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ),
      ∃ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
        φ 0 = 0 ∧ ∃ K : ℝ≥0, LipschitzOnWith K φ (Metric.ball 0 r) ∧
          ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ),
            ‖y‖ < r → |t| < r →
            (x + Q'.symm (WithLp.toLp 2 (y, t)) ∈ section3GapSet Set.univ a Q ε R h 0 R ↔
              φ y < t) := by
  obtain ⟨g, hgext⟩ := section3_graph_lipschitz_extensions hg
  have heq := section3_gap_set_congr_graphs a Q ε R h g (fun i => (hgext i).2)
  have hxg : x ∈ frontier (section3GapSet Set.univ a Q ε R g 0 R) := by rwa [← heq]
  have hcases := section3_gap_frontier_cases a Q ε R g
    (fun i => (hgext i).1.continuous) hxg
  have hy : (Q (x - a)).fst ∈ Metric.ball 0 R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hxR
  have hsep : 0 < (ε / 2 + g 0 (Q (x - a)).fst) -
      (-ε / 2 + g 1 (Q (x - a)).fst) := by
    rw [← (hgext 0).2 hy, ← (hgext 1).2 hy]
    exact lt_of_lt_of_le hε (section3_graph_gap_lower_bound hc₁ hg hy)
  rcases hcases.2.2.2 with hr | hb | ht
  · exact (lt_irrefl R (hr ▸ hxR)).elim
  · have htop : (Q (x - a)).snd < ε / 2 + g 0 (Q (x - a)).fst := by
      linarith only [hb, hsep]
    obtain ⟨r, hr, φ, hφ, hφL, hchart⟩ := section3_gap_lower_chart a Q ε R g
      _ (hgext 0).1.continuous (hgext 1).1 x hxR hb htop
    exact ⟨r, hr, Q, φ, hφ, _, hφL, by simpa only [heq] using hchart⟩
  · have hbot : -ε / 2 + g 1 (Q (x - a)).fst < (Q (x - a)).snd := by
      linarith only [ht, hsep]
    obtain ⟨r, hr, Q', φ, hφ, hφL, hchart⟩ := section3_gap_upper_chart a Q ε R g
      _ (hgext 0).1 (hgext 1).1.continuous x hxR hbot ht
    exact ⟨r, hr, Q', φ, hφ, _, hφL, by simpa only [heq] using hchart⟩

end PaperFormalization.Internal
