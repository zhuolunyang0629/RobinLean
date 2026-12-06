module

public import PaperFormalization.Internal.Section5UHThinSymmetricCore
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

/-! # Section 5 (Lemma 5.5): `section5_thin_plus_phase_symmetric`

The exponent choices: `n ≥ 3` uses the fixed `β₁ ≤ α(∞)/2` (first clause of Proposition 5.1, `a ≥ α(∞)`); `n = 2`
uses `β = min(a, σ')` with `σ' ∈ {β₁, β₁/2}` and `κ = min(min κ₀ γ₀) (γ₀ β₁/2) ≤ γβ`. All of `C, κ, β₁`
are chosen before `γ`. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

/-! ### The symmetric thin plus-phase estimate -/

theorem section5_thin_plus_phase_symmetric : thin_plus_phase_symmetric_statement := by
  intro hT51 hS3 n hn γ₀ μ R c₁ σ θ M hμ hR hσ hσ1 hγ₀ hc₁ hθ hθ1 hM
  by_cases hn3 : 3 ≤ n
  · -- `n ≥ 3`: the fixed exponent `β₁ ≤ α(∞)/2`
    have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    obtain ⟨αi, hαi⟩ : ∃ αi : ℝ, αi = (-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2))) / 2 := ⟨_, rfl⟩
    have hαpos : 0 < αi := by rw [hαi]; exact (section5_ts_alpha_ge3 hnr one_pos).1
    obtain ⟨β₁, hβ₁def⟩ : ∃ β₁ : ℝ≥0, β₁ = min (min σ θ) (Real.toNNReal (αi / 2)) := ⟨_, rfl⟩
    have hβ₁pos : 0 < β₁ := by
      rw [hβ₁def]; exact lt_min (lt_min hσ hθ) (Real.toNNReal_pos.2 (by linarith))
    have hβ₁σ : β₁ ≤ σ := by rw [hβ₁def]; exact (min_le_left _ _).trans (min_le_left _ _)
    have hβ₁θ : β₁ ≤ θ := by rw [hβ₁def]; exact (min_le_left _ _).trans (min_le_right _ _)
    have hβ₁α : (β₁ : ℝ) ≤ αi / 2 := by
      have h1 : β₁ ≤ Real.toNNReal (αi / 2) := by rw [hβ₁def]; exact min_le_right _ _
      have h2 := NNReal.coe_le_coe.2 h1
      rwa [Real.coe_toNNReal _ (by linarith)] at h2
    have hβ₁r : (0 : ℝ) < β₁ := by exact_mod_cast hβ₁pos
    obtain ⟨C₀, hC₀, hcore⟩ := section5_ts_core hT51 hS3 n hn γ₀ μ R c₁ σ θ M hμ hR hσ hσ1 hγ₀
      hc₁ hθ hθ1 hM β₁ hβ₁pos hβ₁σ hβ₁θ (β₁ : ℝ) hβ₁r
    refine ⟨C₀, γ₀ * β₁, hC₀, mul_pos hγ₀ hβ₁r, β₁, hβ₁pos, hβ₁σ, hβ₁θ, ?_⟩
    intro γ hγ hγγ
    have hαle := (section5_ts_alpha_ge3 hnr (mul_pos hμ hγ)).2
    rw [← hαi] at hαle
    have hp : 1 + (β₁ : ℝ) - 2 * (1 / 2 : ℝ) = β₁ := by ring
    have hlt : 1 + (β₁ : ℝ) - 2 * (1 / 2 : ℝ) < min ((-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ)))) / 2) 1 := by
      rw [hp]; linarith
    refine ⟨β₁, hβ₁pos, le_rfl, fun _ => rfl, mul_le_mul_of_nonneg_right hγγ hβ₁r.le, ?_⟩
    refine hcore C₀ le_rfl γ hγ hγγ (ne_of_lt hlt) ?_ β₁ ?_
    · rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)]; linarith
    · rw [min_eq_right hlt.le, hp]
  · -- `n = 2`: the exponent `min(a, σ')` with `σ' ∈ {β₁, β₁/2}` and `κ ≤ γβ`
    have hn2 : n = 2 := by omega
    have hnr : (n : ℝ) = 2 := by rw [hn2]; norm_num
    obtain ⟨β₁, hβ₁def⟩ : ∃ β₁ : ℝ≥0, β₁ = min σ θ := ⟨_, rfl⟩
    have hβ₁pos : 0 < β₁ := by rw [hβ₁def]; exact lt_min hσ hθ
    have hβ₁σ : β₁ ≤ σ := by rw [hβ₁def]; exact min_le_left _ _
    have hβ₁θ : β₁ ≤ θ := by rw [hβ₁def]; exact min_le_right _ _
    have hβ₁r : (0 : ℝ) < β₁ := by exact_mod_cast hβ₁pos
    have hβ₁2 : (0 : ℝ≥0) < β₁ / 2 := by positivity
    have hb2 : ((β₁ / 2 : ℝ≥0) : ℝ) = (β₁ : ℝ) / 2 := by simp [NNReal.coe_div]
    have hhalf : β₁ / 2 ≤ β₁ := by
      rw [← NNReal.coe_le_coe, hb2]; linarith
    obtain ⟨Ca, hCa, hcoreA⟩ := section5_ts_core hT51 hS3 n hn γ₀ μ R c₁ σ θ M hμ hR hσ hσ1 hγ₀
      hc₁ hθ hθ1 hM β₁ hβ₁pos hβ₁σ hβ₁θ ((β₁ : ℝ) / 4) (by positivity)
    obtain ⟨Cb, hCb, hcoreB⟩ := section5_ts_core hT51 hS3 n hn γ₀ μ R c₁ σ θ M hμ hR hσ hσ1 hγ₀
      hc₁ hθ hθ1 hM (β₁ / 2) hβ₁2 (hhalf.trans hβ₁σ) (hhalf.trans hβ₁θ) ((β₁ : ℝ) / 4) (by positivity)
    have hκ₀ : 0 < 4 / (μ * (1 + Real.sqrt (1 + 8 / (μ * γ₀)))) := by positivity
    refine ⟨max Ca Cb, min (min (4 / (μ * (1 + Real.sqrt (1 + 8 / (μ * γ₀))))) γ₀)
      (γ₀ * ((β₁ : ℝ) / 2)), lt_max_of_lt_left hCa, lt_min (lt_min hκ₀ hγ₀) (by positivity),
      β₁, hβ₁pos, hβ₁σ, hβ₁θ, ?_⟩
    intro γ hγ hγγ
    obtain ⟨hαpos, hκα⟩ := section5_ts_alpha_two hnr hμ hγ₀ hγγ
    set α := (-((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ)))) / 2
      with hα
    have hapos : 0 < min α 1 := lt_min hαpos one_pos
    by_cases hcase : (β₁ : ℝ) / 4 ≤ |1 + (β₁ : ℝ) - 2 * (1 / 2 : ℝ) - min α 1|
    · have hp : 1 + (β₁ : ℝ) - 2 * (1 / 2 : ℝ) = β₁ := by ring
      have hne : 1 + (β₁ : ℝ) - 2 * (1 / 2 : ℝ) ≠ min α 1 := by
        intro heq; rw [heq, sub_self, abs_zero] at hcase; linarith
      have hm0 : 0 ≤ min (min α 1) (1 + (β₁ : ℝ) - 2 * (1 / 2 : ℝ)) :=
        le_min hapos.le (by rw [hp]; exact hβ₁r.le)
      refine ⟨Real.toNNReal (min (min α 1) (1 + (β₁ : ℝ) - 2 * (1 / 2 : ℝ))), ?_, ?_,
        fun h3 => absurd h3 hn3, ?_, ?_⟩
      · exact Real.toNNReal_pos.2 (lt_min hapos (by rw [hp]; exact hβ₁r))
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hm0]
        exact (min_le_right _ _).trans (le_of_eq hp)
      · rw [Real.coe_toNNReal _ hm0]
        exact section5_ts_kappa hγ hγγ hκα (by rw [hp]; linarith) (by positivity)
      · exact hcoreA (max Ca Cb) (le_max_left _ _) γ hγ hγγ hne hcase _ (Real.coe_toNNReal _ hm0)
    · rw [not_le] at hcase
      have hp : 1 + ((β₁ / 2 : ℝ≥0) : ℝ) - 2 * (1 / 2 : ℝ) = (β₁ : ℝ) / 2 := by rw [hb2]; ring
      have ha := (abs_lt.1 hcase).2
      have hlt : 1 + ((β₁ / 2 : ℝ≥0) : ℝ) - 2 * (1 / 2 : ℝ) < min α 1 := by rw [hp]; linarith
      have hδ : (β₁ : ℝ) / 4 ≤ |1 + ((β₁ / 2 : ℝ≥0) : ℝ) - 2 * (1 / 2 : ℝ) - min α 1| := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt), hp]; linarith
      have hm0 : 0 ≤ min (min α 1) (1 + ((β₁ / 2 : ℝ≥0) : ℝ) - 2 * (1 / 2 : ℝ)) :=
        le_min hapos.le (by rw [hp]; positivity)
      refine ⟨Real.toNNReal (min (min α 1) (1 + ((β₁ / 2 : ℝ≥0) : ℝ) - 2 * (1 / 2 : ℝ))), ?_, ?_,
        fun h3 => absurd h3 hn3, ?_, ?_⟩
      · exact Real.toNNReal_pos.2 (lt_min hapos (by rw [hp]; positivity))
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hm0]
        exact (min_le_right _ _).trans (by rw [hp]; linarith)
      · rw [Real.coe_toNNReal _ hm0]
        exact section5_ts_kappa hγ hγγ hκα (le_of_eq hp.symm) (by positivity)
      · exact hcoreB (max Ca Cb) (le_max_right _ _) γ hγ hγγ (ne_of_lt hlt) hδ _
          (Real.coe_toNNReal _ hm0)

end PaperFormalization.Internal
