module

public import PaperFormalization.Internal.Section8MCMain
public import PaperFormalization.Internal.Section8StatementsTop
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # Section 8: the mean control `section8_mean_control`

Variable-bonding mean control: on an admissible patch the distance between the mean of `u` on `N₂` and the
Robin-weighted centre `cΓ` is bounded by `C (1 + Λ)` times the right side of the second estimate.
Route: the constant-bonding proof (`Section3MeanControl*`) with the Robin weights `1/Γᵢ(t)`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

/-- Section 8: the variable mean control. -/
theorem section8_mean_control : A52.s8_mean_control_statement := by
  intro n hn β hβ hβ1 γ₀ Λ R c₁ c₂ hγ₀ hR hc₁ hc₂
  obtain ⟨κ₁, κ₂, hκ₁, hκ₁₂, hD1⟩ := section3_patch_geometry (n - 1) R c₁ c₂ hR hc₁ hc₂
  obtain ⟨φ₀, M₁, M₂, hφ₀, hM₁0, hM₂0, hφ₀01, hφ₀one, hφ₀s, hM₁, hM₂⟩ :=
    section3MC_exists_bump (n - 1)
  have hκ₂ : 0 < κ₂ := lt_of_lt_of_le hκ₁ hκ₁₂
  refine ⟨s8MCC n R (max Λ γ₀) γ₀ κ₁ κ₂ c₂ M₁ M₂, ?_, ?_⟩
  · unfold s8MCC s8MCK
    have : 0 < max Λ γ₀ := lt_max_of_lt_right hγ₀
    positivity
  intro ε hε hεR a Q h hgeom W hb hl hW Γ g u hbond hg hrob x₀ hx₀ ξ r hlegal N N₂ S G J eₙ v hv
    hvu hsup
  have h0R : (0 : E (n - 1)) ∈ Metric.ball (0 : E (n - 1)) R := Metric.mem_ball_self hR
  have hΛγ : γ₀ ≤ Λ := ((hbond 0).1 0 h0R).1.trans ((hbond 0).1 0 h0R).2
  have hΛ0 : 0 < Λ := lt_of_lt_of_le hγ₀ hΛγ
  rw [max_eq_left hΛγ]
  have hξR : ξ ∈ Metric.ball 0 R := by
    have h1 := hx₀.2.2.2.2
    rw [Metric.mem_ball, dist_zero_right]
    simp only [sub_zero] at h1
    change ‖ξ‖ < R / 2 at h1
    linarith
  obtain ⟨hr, hξ4, hε16, hrR, hball2, h0S, hballS, hthick'⟩ : 0 < r ∧ ‖ξ‖ ≤ 4 * r ∧
      ε ≤ 16 * r ^ 2 ∧ r ≤ R / 2 ∧ Metric.ball ξ (2 * r) ⊆ Metric.ball 0 R ∧
      (0 : E (n - 1)) ∈ S ∧ Metric.ball ξ (2 * r) ⊆ S ∧
      ∀ t ∈ Metric.ball ξ (2 * r), ‖t‖ ≤ 6 * r ∧
        κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2 :=
    hD1 ε h ξ hε hgeom hξR hlegal
  have hx₀N : x₀ ∈ section3GapSet (W : Set (E n)) a Q ε R h ξ (2 * r) := by
    rw [section3MC_gap_eq hW ξ (2 * r)]
    exact ⟨hx₀.1, Metric.mem_ball_self (by linarith)⟩
  have hthick : ∀ t ∈ Metric.ball ξ (2 * r),
      κ₁ * r ^ 2 ≤ ε + h 0 t - h 1 t ∧ ε + h 0 t - h 1 t ≤ κ₂ * r ^ 2 :=
    fun t ht => (hthick' t ht).2
  have hB2 : Metric.ball ξ r ⊆ Metric.ball ξ (2 * r) := Metric.ball_subset_ball (by linarith)
  have hball : Metric.ball ξ r ⊆ Metric.ball 0 R := hB2.trans hball2
  obtain ⟨hφ, hφc, hφs, hφsB, hφ01, hφone, hφR, hφM₁, hφM₂⟩ :=
    section3MC_mp_test hφ₀ hφ₀01 hφ₀one hφ₀s hM₁ hM₂ hr hball a Q
  have hΦ := section3MC_mp_phi hgeom hr hball hφ hφc hφsB hφ01 hφone
  obtain ⟨hN₂open, -⟩ := section3MC_grad_ae W hW u ξ (2 * r) hv hvu
  have hN₂pos := (hN₂open.measure_pos volume ⟨x₀, hx₀N⟩).ne'
  have hKpos : 0 < s8MCC n R Λ γ₀ κ₁ κ₂ c₂ M₁ M₂ * (1 + Λ) := by
    unfold s8MCC s8MCK
    positivity
  refine section3MC_mp_cases hKpos (Real.rpow_pos_of_pos hr _) hr
    (fun hLne hSne hG0ne hG1ne => ?_)
  exact s8MC_mp_core hn hβ hβ1 hγ₀ hR hc₁ hc₂ hκ₁ hκ₂ hM₁0 hM₂0 hε hφ hφc hφs hφsB hφ01
    hφM₁ hφM₂ hgeom hb hl hW hbond hg hrob hφR hr hξ4 hrR hε16 hball2 h0S hballS hthick hN₂pos hΦ
    hv hvu hLne hSne hG0ne hG1ne

end PaperFormalization.Internal

end
