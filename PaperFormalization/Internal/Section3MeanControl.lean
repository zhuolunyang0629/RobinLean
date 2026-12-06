module

public import PaperFormalization.Internal.Section3MeanControlMain
public import PaperFormalization.Internal.Section3MeanControlStatement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.DefEqTransformations

/-! # Section 3 mean control: `section3_mean_control`

Part of the proof of `section3_mean_control`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- Mean control (Theorem 3.1): on a legal patch, the distance between the mean of
`u` on `N₂` and the origin datum centre is controlled by `C (1 + γ)` times the right side of the
second estimate, with `C` depending only on `(n, R, c₁, c₂)`. -/
theorem section3_mean_control : section3_mean_control_statement := by
  intro n hn β hβ hβ1 γ₀ R c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨κ₁, κ₂, hκ₁, hκ₁₂, hD1⟩ := section3_patch_geometry (n - 1) R c₁ c₂ hR hc₁ hc₂
  obtain ⟨φ₀, M₁, M₂, hφ₀, hM₁0, hM₂0, hφ₀01, hφ₀one, hφ₀s, hM₁, hM₂⟩ :=
    section3MC_exists_bump (n - 1)
  have hκ₂ : 0 < κ₂ := lt_of_lt_of_le hκ₁ hκ₁₂
  refine ⟨(2 * (1 / 4 : ℝ) ^ (n - 1))⁻¹ *
      (((n - 1 : ℕ) : ℝ) * (M₂ * κ₂ + 10 * c₂ * M₁) * (κ₂ / κ₁ * 2 ^ (n - 1)) +
        ((n - 1 : ℕ) : ℝ) * (15 * c₂ * M₁ * κ₂) * (R / 2) + 2 * (1 + c₂) * (κ₂ / κ₁ * 2 ^ (n - 1)) +
        2 * (1 + c₂) * κ₂ * (R / 2) + 5 * c₂ + 5 * (1 + c₂)), by positivity, ?_⟩
  intro γ ε hγ hε hεR a Q h hgeom W hb hl hW g u hg hrob x₀ hx₀ ξ r hlegal N N₂ S G J eₙ v hv
    hvu hsup
  have hξR : ξ ∈ Metric.ball 0 R := by
    have h1 := hx₀.2.2.2.2
    rw [Metric.mem_ball, dist_zero_right]
    simp only [sub_zero] at h1
    change ‖ξ‖ < R / 2 at h1
    linarith
  obtain ⟨hr, hξ4, -, hrR, hball2, h0S, hballS, hthick'⟩ : 0 < r ∧ ‖ξ‖ ≤ 4 * r ∧
      ε ≤ 16 * r ^ 2 ∧ r ≤ R / 2 ∧ Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R ∧
      (0 : E (n - 1)) ∈ S ∧ Metric.ball ξ (2 * r) ⊆ S ∧
      ∀ t ∈ Metric.ball ξ (2 * r), ‖t‖ ≤ 6 * r ∧
        κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2 :=
    hD1 ε h ξ hε hgeom hξR hlegal
  have hx₀N : x₀ ∈ section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r) := by
    rw [section3MC_gap_eq hW ξ (2 * r)]
    exact ⟨hx₀.1, Metric.mem_ball_self (by linarith)⟩
  exact section3MC_main_patch hn hβ hβ1 hγ₀ hR hc₁ hc₂ hκ₁ hκ₂ hM₁0 hM₂0 hγ hε hφ₀ hφ₀01
    hφ₀one hφ₀s hM₁ hM₂ hgeom hb hl hW hg hrob hr hξ4 hrR hball2 h0S hballS
    (fun t ht => (hthick' t ht).2) hx₀N hv hvu

end PaperFormalization.Internal
