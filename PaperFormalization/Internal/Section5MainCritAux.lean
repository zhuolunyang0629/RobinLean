module

public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section5WeightedNorm
public import PaperFormalization.Frozen.Section5SphereProbability
public import PaperFormalization.Internal.Section5UHStatementsA5A1
public import PaperFormalization.Internal.Section5UHStatementsA4s
public import PaperFormalization.Internal.Section5MainStatements6
public import PaperFormalization.Internal.Section5WeightedBoundsForcing
public import PaperFormalization.Internal.Section5MainStepSymArith
public import PaperFormalization.Internal.Section5MainIterSymStep
public import PaperFormalization.Internal.Section5MainIterSymIter
public import PaperFormalization.Internal.Section5MainCritArith
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-! # Theorem 1.1, critical case: auxiliary steps

The `N` the symmetric step steps at `μγ = 1` with `τ = 1/(N+1) ≤ σ/2` (`σ' = τ ≤ 2s_k`, `p_k = (k+1)τ ≤ 1 − τ`,
`δ = τ`), ending at `|∇V| ≤ K_N q^{−τ/2}`; its `q^{−1/2}` form; `κ = 1/k₀' + 1/k₁' ≤ 2/k₀`; the
`G̃₂` weight at `(0, 1/2)` keeping `κ` (`section5_power_forcing_weight` with `β = 0`); the clamped profile bound. -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology

namespace PaperFormalization.Internal

open PaperFormalization PaperFormalization.Section2 PaperFormalization.Section3
  PaperFormalization.Section4 PaperFormalization.Section5

/-- `N` the symmetric step steps at `μγ = 1`: `|∇V| ≤ K_N q^{−τ/2}` with `0 < 2τ ≤ σ`. -/
theorem section5_crit_iter (hSS : main_step_symmetric_statement)
    (hT51 : section5_reduced_decay_statement) (hS3 : section3_local_estimates_statement)
    (n : ℕ) (hn : 2 ≤ n) (μ R₀ c₁ k₀ : ℝ) (σ θ : ℝ≥0) (M : Fin 2 → ℝ)
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hc₁ : 0 < c₁) (hk₀ : 0 < k₀) (hθ : 0 < θ) (hθ1 : θ < 1) (hM : ∀ i, 0 ≤ M i)
    (γ : ℝ) (hγ : 0 < γ) (β : ℝ≥0) (C₆ K : ℝ) (hβ : 0 < β) (hC₆ : 0 ≤ C₆) (hK : 0 ≤ K)
    (hμγ : μ * γ = 1) :
    ∃ τ KN : ℝ, 0 < τ ∧ 2 * τ ≤ (σ : ℝ) ∧ τ ≤ 1 ∧ 0 ≤ KN ∧
      section5_iters_bound n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 γ hγ β C₆ K KN (-(τ / 2)) := by
  have hσ0 : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hσ1' : (σ : ℝ) < 1 := by exact_mod_cast hσ1
  have hNx := exists_nat_gt (2 / (σ : ℝ))
  obtain ⟨N, hN⟩ := hNx
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hτx : ∃ τ : ℝ, τ = 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨τ, hτdef⟩ := hτx
  have hτ0 : 0 < τ := by rw [hτdef]; positivity
  have hNτ : ((N : ℝ) + 1) * τ = 1 := by rw [hτdef]; field_simp [hN1.ne']
  have hτσ2 : 2 * τ ≤ (σ : ℝ) := by
    have h1 : 2 < (N : ℝ) * σ := by rwa [div_lt_iff₀ hσ0] at hN
    have e : ((N : ℝ) + 1) * (2 * τ) = 2 := by linear_combination 2 * hNτ
    nlinarith
  have hτ1 : τ ≤ 1 := by linarith
  have hαx : ∃ α : ℝ, α = (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 + 4 * ((n : ℝ) - 2 + 2 / (μ * γ)))) / 2 := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ := hαx
  have hα1 : α = 1 := by rw [hα]; exact section5_crit_alpha_eq_one (by exact_mod_cast hn) hμγ
  have hNk : ∀ k : ℕ, k < N → 0 ≤ 1 / 2 - (k : ℝ) * τ / 2 ∧ ((k : ℝ) + 1) * τ + τ ≤ min α 1 ∧
      (μ * γ ≠ 1 → τ ≤ (β : ℝ) + 2 * (1 / 2 - (k : ℝ) * τ / 2)) ∧
      (μ * γ = 1 → τ ≤ 2 * (1 / 2 - (k : ℝ) * τ / 2)) := by
    intro k hk
    have hk' : (k : ℝ) + 2 ≤ (N : ℝ) + 1 := by exact_mod_cast (show k + 2 ≤ N + 1 by omega)
    have h1 : ((k : ℝ) + 2) * τ ≤ 1 := by
      rw [← hNτ]; exact mul_le_mul_of_nonneg_right hk' hτ0.le
    have e1 : ((k : ℝ) + 2) * τ = (k : ℝ) * τ + 2 * τ := by ring
    have e2 : ((k : ℝ) + 1) * τ = (k : ℝ) * τ + τ := by ring
    rw [hα1, min_self]
    exact ⟨by linarith, by linarith, fun h => absurd hμγ h, fun _ => by linarith⟩
  have hit := section5_iters_iterate hSS hT51 hS3 n hn μ R₀ c₁ k₀ σ θ M hμ hR₀ hσ hσ1 hc₁ hk₀ hθ
    hθ1 hM γ hγ β C₆ K hβ hC₆ hK α hα τ τ hτ0 (by linarith) hτ0 N hNk
  obtain ⟨KN, hKN, hBN⟩ := hit
  have hsN : 1 / 2 - (N : ℝ) * τ / 2 = τ / 2 := by
    have e : ((N : ℝ) + 1) * τ = (N : ℝ) * τ + τ := by ring
    linarith
  rw [hsN] at hBN
  exact ⟨τ, KN, hτ0, hτσ2, hτ1, hKN, hBN⟩

/-- `K_N q^{−τ/2} ≤ K_N max(1, R₀²) q^{−1/2}` on `Ω_{R₀/2}`. -/
theorem section5_crit_grad_half {n : ℕ} {R₀ ε KN τ : ℝ} (hε : 0 < ε) (hεR : ε ≤ R₀ ^ 2 / 16)
    (hKN : 0 ≤ KN) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hgrad : ∀ x ∈ section3GapSet Set.univ a Q ε R₀ h 0 (R₀ / 2),
      ‖fderiv ℝ V x‖ ≤ KN * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(τ / 2))) :
    ∀ x ∈ section3GapSet Set.univ a Q ε R₀ h 0 (R₀ / 2),
      ‖fderiv ℝ V x‖ ≤ KN * max 1 (R₀ ^ 2) * (ε + ‖(Q (x - a)).fst‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  intro x hx
  have hξ : ‖(Q (x - a)).fst‖ < R₀ / 2 := by
    have := hx.2.2.2.2; rwa [sub_zero] at this
  have hD : 0 < ε + ‖(Q (x - a)).fst‖ ^ 2 := by positivity
  have hDX : ε + ‖(Q (x - a)).fst‖ ^ 2 ≤ R₀ ^ 2 := by
    nlinarith [norm_nonneg (Q (x - a)).fst, mul_self_lt_mul_self (norm_nonneg (Q (x - a)).fst) hξ]
  exact (hgrad x hx).trans (section5_stepsym_grad_half hKN hD hDX (by linarith) (by linarith))

/-- `κ = 1/k₀' + 1/k₁' ∈ [0, 2/k₀]`. -/
theorem section5_crit_kappa {k₀ : ℝ} {k : Fin 2 → ℝ} (hk₀ : 0 < k₀) (hk : ∀ i, k₀ ≤ k i) :
    0 ≤ 1 / k 0 + 1 / k 1 ∧ 1 / k 0 + 1 / k 1 ≤ 2 / k₀ := by
  have hk0 : 0 < k 0 := lt_of_lt_of_le hk₀ (hk 0)
  have hk1 : 0 < k 1 := lt_of_lt_of_le hk₀ (hk 1)
  have e0 : 1 / k 0 ≤ 1 / k₀ := one_div_le_one_div_of_le hk₀ (hk 0)
  have e1 : 1 / k 1 ≤ 1 / k₀ := one_div_le_one_div_of_le hk₀ (hk 1)
  have e2 : 2 / k₀ = 1 / k₀ + 1 / k₀ := by ring
  exact ⟨by positivity, by linarith⟩

/-- The `G̃₂` weight at `(1 − 1, 1/2)` keeping `κ` (`section5_power_forcing_weight`, `β = 0`). -/
theorem section5_crit_G2_weight {d : ℕ} {R ε μ C₆ κ : ℝ} (hR : 0 < R) (hε : 0 < ε) (hμ : 0 < μ)
    (hC₆ : 0 ≤ C₆) (hκ : 0 ≤ κ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (hG : AEStronglyMeasurable G
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ {0})))
    (hb : ∀ᵐ t ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R),
      |G t| ≤ μ⁻¹ * C₆ * κ * ‖t‖) :
    section5WeightedNorm ε hε (1 - 1) (1 / 2) (Metric.ball 0 R) G ≤
      ENNReal.ofReal (μ⁻¹ * C₆ * κ) := by
  have hw := section5_power_forcing_weight d R ε hR hε 0 1 (1 / 2) (μ⁻¹ * C₆ * κ) G
    (mul_nonneg (mul_nonneg (inv_pos.2 hμ).le hC₆) hκ) (by norm_num) (by norm_num) (by norm_num) hG
    (by filter_upwards [hb] with t ht; rwa [add_zero, Real.rpow_one])
  refine hw.trans (le_of_eq ?_)
  rw [show (0 : ℝ) - 1 + 2 * (1 / 2) = 0 by norm_num, Real.rpow_zero, mul_one]

/-- The reduced two-part sphere bound gives the clamped critical profile on `(0, R/4)`. -/
theorem section5_crit_decay_profile {d : ℕ} (hd : 1 ≤ d) {R A₁ A₂ B κ : ℝ}
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    (hdec : ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < R / 2 / 2 →
      eLpNorm (fun t => b t - 0) 2 (section5SphereProbability d hd ρ hρ) ≤
        ENNReal.ofReal ((A₁ + A₂ * κ) * ρ + B * κ * (ρ * Real.log (R / 2 / ρ)))) :
    ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ < R / 4 →
      eLpNorm (fun t => b t - 0) 2 (section5SphereProbability d hd ρ hρ) ≤
        ENNReal.ofReal (max 0 ((A₁ + A₂ + B) * ρ * (1 + κ * Real.log (R / ρ)))) := by
  intro ρ hρ hρR
  refine (hdec ρ hρ (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  exact (section5_crit_profile_le hρ hρR hA₁ hA₂ hB hκ).trans (le_max_right _ _)

/-- The clamp is inactive below `R`. -/
theorem section5_crit_phi_le {R CΦ κ ρ : ℝ} (hCΦ : 0 ≤ CΦ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hρR : ρ < R) :
    max 0 (CΦ * ρ * (1 + κ * Real.log (R / ρ))) ≤ CΦ * ρ * (1 + κ * Real.log (R / ρ)) := by
  have hlog : 0 ≤ Real.log (R / ρ) := Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)
  have hκl := mul_nonneg hκ hlog
  exact max_le (mul_nonneg (mul_nonneg hCΦ hρ.le) (by linarith)) le_rfl

end PaperFormalization.Internal

end
