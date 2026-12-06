module

public import PaperFormalization.Frozen.Section3GraphGeometry
import PaperFormalization.Internal.NormCharacterization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quantitative graph data for the full gap

The frozen sum bound controls values and first derivatives on the open ball.
The mean value inequality gives Lipschitz restrictions, which have real-valued
extensions. The closed-ball bounds below concern these extensions and their
limiting values, without requiring any control of the original graphs off the ball.
-/

set_option autoImplicit false

public section

open scoped ENNReal NNReal BigOperators
open PaperFormalization.Section3
namespace PaperFormalization.Internal

theorem section3_graph_sup_bounds {d : ℕ} {R c₁ c₂ : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (i : Fin 2)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Metric.ball 0 R) :
    |h i y| ≤ max c₂ 0 ∧ ‖fderiv ℝ (h i) y‖ ≤ max c₂ 0 := by
  let q : Fin 2 → ℝ≥0∞ := fun j =>
    section3SupNorm (Metric.ball 0 R) (h j) +
      section3SupNorm (Metric.ball 0 R) (fderiv ℝ (h j)) +
      section3HolderSeminorm 1 (Metric.ball 0 R) (fderiv ℝ (h j))
  have hi : q i ≤ ENNReal.ofReal (max c₂ 0) :=
    (Finset.single_le_sum (fun j hj => bot_le) (Finset.mem_univ i)).trans
      (hg.2.2.trans (ENNReal.ofReal_le_ofReal (le_max_left c₂ 0)))
  have hv : section3SupNorm (Metric.ball 0 R) (h i) ≤ q i := by
    exact (le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  have hd : section3SupNorm (Metric.ball 0 R) (fderiv ℝ (h i)) ≤ q i := by
    exact (le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  exact ⟨by simpa only [Real.norm_eq_abs] using
      (section3SupNorm_le_iff _ _ _ (le_max_right c₂ 0)).mp (hv.trans hi) y hy,
    (section3SupNorm_le_iff _ _ _ (le_max_right c₂ 0)).mp (hd.trans hi) y hy⟩

theorem section3_graph_lipschitz {d : ℕ} {R c₁ c₂ : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) (i : Fin 2) :
    LipschitzOnWith (⟨max c₂ 0, le_max_right c₂ 0⟩ : ℝ≥0) (h i) (Metric.ball 0 R) := by
  apply (convex_ball (0 : EuclideanSpace ℝ (Fin d)) R).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
  · intro y hy
    exact ((hg.1 i).2.2.differentiableOn_one y hy).differentiableAt
      (Metric.isOpen_ball.mem_nhds hy)
  · intro y hy
    exact_mod_cast (section3_graph_sup_bounds hg i hy).2

theorem section3_graph_lipschitz_extensions {d : ℕ} {R c₁ c₂ : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : section3_graph_geometry R c₁ c₂ h) :
    ∃ g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ,
      ∀ i, LipschitzWith (⟨max c₂ 0, le_max_right c₂ 0⟩ : ℝ≥0) (g i) ∧
        Set.EqOn (h i) (g i) (Metric.ball 0 R) := by
  have hext (i : Fin 2) := (section3_graph_lipschitz hg i).extend_real
  exact ⟨fun i => (hext i).choose, fun i => (hext i).choose_spec⟩

theorem section3_graph_gap_lower_bound {d : ℕ} {R c₁ c₂ ε : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc₁ : 0 ≤ c₁) (hg : section3_graph_geometry R c₁ c₂ h)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Metric.ball 0 R) :
    ε ≤ (ε / 2 + h 0 y) - (-ε / 2 + h 1 y) := by
  have hsep := hg.2.1 y hy
  have hnonneg := mul_nonneg hc₁ (sq_nonneg ‖y‖)
  linarith only [hsep, hnonneg]


/-- Bounds on a continuous extension refer to its limiting values, including on the sphere. -/
theorem section3_graph_extension_closed_bounds {d : ℕ} {R c₁ c₂ ε : ℝ}
    {h : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hR : 0 < R) (hc₁ : 0 ≤ c₁) (hg : section3_graph_geometry R c₁ c₂ h)
    (g : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (hc : ∀ i, Continuous (g i))
    (heq : ∀ i, Set.EqOn (h i) (g i) (Metric.ball 0 R))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Metric.closedBall 0 R) :
    (∀ i, |g i y| ≤ max c₂ 0) ∧
      ε ≤ (ε / 2 + g 0 y) - (-ε / 2 + g 1 y) := by
  have hyc : y ∈ closure (Metric.ball 0 R) := by rwa [closure_ball 0 hR.ne']
  constructor
  · intro i
    apply le_on_closure (s := Metric.ball 0 R) _ (hc i).abs.continuousOn continuousOn_const hyc
    intro z hz
    rw [← heq i hz]
    exact (section3_graph_sup_bounds hg i hz).1
  · apply le_on_closure (s := Metric.ball 0 R) _ continuousOn_const
      ((continuous_const.add (hc 0)).sub (continuous_const.add (hc 1))).continuousOn hyc
    intro z hz
    change ε ≤ (ε / 2 + g 0 z) - (-ε / 2 + g 1 z)
    rw [← heq 0 hz, ← heq 1 hz]
    exact section3_graph_gap_lower_bound hc₁ hg hz

end PaperFormalization.Internal
