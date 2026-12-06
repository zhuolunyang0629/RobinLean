module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
public import PaperFormalization.Internal.Section5IterationDyadic
public import PaperFormalization.Internal.Section5IterationSeq

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

theorem section5_resonance_iteration : ∀ R₀ : ℝ, 0 < R₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ (a M : ℝ) (osc : ℝ → ℝ),
      0 ≤ a → a ≤ 1 → 0 ≤ M →
      (∀ r, 0 < r → r ≤ R₀ → 0 ≤ osc r) →
      (∀ ρ R, 0 < ρ → ρ < R → R ≤ R₀ →
        osc ρ ≤ (ρ / R) ^ a * osc R + M * R ^ a) →
      ∀ ρ, 0 < ρ → ρ < R₀ / 2 →
        osc ρ ≤ C * (M + osc R₀) * ρ ^ a * Real.log (R₀ / ρ) := by
  intro R₀ hR₀
  have hℓ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΛ : (1 : ℝ) ≤ max 1 R₀⁻¹ := le_max_left _ _
  refine ⟨6 * max 1 R₀⁻¹ / Real.log 2, by positivity, ?_⟩
  intro a M osc ha0 ha1 hM hnn hstep ρ hρ hρ2
  have hA : 0 ≤ osc R₀ := hnn R₀ hR₀ le_rfl
  have hρR : ρ ≤ R₀ := by linarith
  obtain ⟨k, hk1, hk2, hint⟩ :=
    section5_iteration_interp R₀ a a M osc hR₀ ha0 hM hnn hstep ρ hρ hρR
  have hRk : ∀ j : ℕ, R₀ / 2 ^ j ≤ R₀ := fun j =>
    div_le_self hR₀.le (one_le_pow₀ (by norm_num))
  have hrec : ∀ j : ℕ, osc (R₀ / 2 ^ (j + 1)) * ((2 : ℝ) ^ a) ^ (j + 1) ≤
      osc (R₀ / 2 ^ j) * ((2 : ℝ) ^ a) ^ j + M * R₀ ^ a * (2 : ℝ) ^ a := by
    intro j
    have h := section5_iteration_rescaled_step R₀ a a a M osc hR₀ hstep j
    simpa using h
  have hy : ∀ j : ℕ, osc (R₀ / 2 ^ j) * ((2 : ℝ) ^ a) ^ j ≤
      osc R₀ + j * (M * R₀ ^ a * (2 : ℝ) ^ a) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hrec j
      push_cast
      nlinarith
  have hy' := hy k
  have hNn : 0 ≤ M * R₀ ^ a := by positivity
  have hs2 : (2 : ℝ) ^ a ≤ 2 := by
    calc (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
      _ = 2 := Real.rpow_one 2
  have hsk : 0 < ((2 : ℝ) ^ a) ^ k := by positivity
  have hinv0 : 0 ≤ (((2 : ℝ) ^ a) ^ k)⁻¹ := by positivity
  have hinv := section5_iteration_inv_pow R₀ ρ a k hR₀ hρ ha0 ha1 hk2
  have hΛm := section5_iteration_inv_rpow_le R₀ a hR₀ ha0 ha1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hc : (k : ℝ) * (M * R₀ ^ a * (2 : ℝ) ^ a) ≤ k * (2 * (M * R₀ ^ a)) := by
    apply mul_le_mul_of_nonneg_left _ hk0
    nlinarith
  have hT1 : osc (R₀ / 2 ^ k) ≤ (osc R₀ + k * (2 * (M * R₀ ^ a))) * (((2 : ℝ) ^ a) ^ k)⁻¹ := by
    calc osc (R₀ / 2 ^ k) = (osc (R₀ / 2 ^ k) * ((2 : ℝ) ^ a) ^ k) * (((2 : ℝ) ^ a) ^ k)⁻¹ := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hinv0
  have hmain : osc ρ ≤ (osc R₀ + (2 * k + 1) * (M * R₀ ^ a)) * (((2 : ℝ) ^ a) ^ k)⁻¹ := by
    have h4 : M * R₀ ^ a / ((2 : ℝ) ^ a) ^ k = M * R₀ ^ a * (((2 : ℝ) ^ a) ^ k)⁻¹ := by
      rw [div_eq_mul_inv]
    rw [h4] at hint
    have h5 : (osc R₀ + (2 * k + 1) * (M * R₀ ^ a)) * (((2 : ℝ) ^ a) ^ k)⁻¹ =
        (osc R₀ + k * (2 * (M * R₀ ^ a))) * (((2 : ℝ) ^ a) ^ k)⁻¹ +
          M * R₀ ^ a * (((2 : ℝ) ^ a) ^ k)⁻¹ := by ring
    linarith
  -- logarithmic comparison
  have hq1 : (k : ℝ) * Real.log 2 ≤ Real.log (R₀ / ρ) := by
    have := Real.log_le_log (by positivity) hk1
    rwa [Real.log_pow] at this
  have hq2 : Real.log 2 < Real.log (R₀ / ρ) := by
    apply Real.log_lt_log (by norm_num)
    rw [lt_div_iff₀ hρ]; linarith
  generalize hLdef : Real.log (R₀ / ρ) = L at hq1 hq2 ⊢
  have hgoal : 6 * max 1 R₀⁻¹ / Real.log 2 * (M + osc R₀) * ρ ^ a * L =
      6 * max 1 R₀⁻¹ * (M + osc R₀) * ρ ^ a * (L / Real.log 2) := by ring
  rw [hgoal]
  have hkq : (k : ℝ) ≤ L / Real.log 2 := by rw [le_div_iff₀ hℓ]; exact hq1
  have h1q : 1 ≤ L / Real.log 2 := by rw [le_div_iff₀ hℓ]; linarith
  generalize L / Real.log 2 = q at hkq h1q
  have hρa : 0 ≤ ρ ^ a := by positivity
  have hRa : R₀ ^ a * (R₀ ^ a)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hr0 : 0 ≤ (R₀ ^ a)⁻¹ := by positivity
  have hA2 : osc R₀ + (2 * k + 1) * (M * R₀ ^ a) ≤ q * (osc R₀ + 3 * (M * R₀ ^ a)) := by
    nlinarith [mul_nonneg hA (sub_nonneg.2 h1q), mul_nonneg hNn (sub_nonneg.2 h1q),
      mul_le_mul_of_nonneg_right hkq hNn]
  have hMr : M * R₀ ^ a * (R₀ ^ a)⁻¹ = M := by rw [mul_assoc, hRa, mul_one]
  have hq0 : 0 ≤ q := by linarith
  have hB : osc R₀ * (R₀ ^ a)⁻¹ + 3 * M ≤ 3 * max 1 R₀⁻¹ * (M + osc R₀) := by
    nlinarith [mul_le_mul_of_nonneg_left hΛm hA, mul_nonneg hA (sub_nonneg.2 hΛ),
      mul_nonneg hM (sub_nonneg.2 hΛ)]
  calc osc ρ ≤ (osc R₀ + (2 * k + 1) * (M * R₀ ^ a)) * (((2 : ℝ) ^ a) ^ k)⁻¹ := hmain
    _ ≤ (q * (osc R₀ + 3 * (M * R₀ ^ a))) * (2 * (ρ ^ a * (R₀ ^ a)⁻¹)) :=
        mul_le_mul hA2 hinv hinv0 (mul_nonneg hq0 (by positivity))
    _ = 2 * ρ ^ a * q * (osc R₀ * (R₀ ^ a)⁻¹ + 3 * M) := by
        linear_combination (6 * ρ ^ a * q) * hMr
    _ ≤ 2 * ρ ^ a * q * (3 * max 1 R₀⁻¹ * (M + osc R₀)) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = 6 * max 1 R₀⁻¹ * (M + osc R₀) * ρ ^ a * q := by ring

end PaperFormalization.Internal
