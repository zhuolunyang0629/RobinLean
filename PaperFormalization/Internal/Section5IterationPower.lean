module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import PaperFormalization.Internal.Section5IterationDyadic
public import PaperFormalization.Internal.Section5IterationSeq

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

theorem section5_power_iteration : ∀ (R₀ p δ : ℝ), 0 < R₀ → 0 < p → 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ (a M : ℝ) (osc : ℝ → ℝ),
      0 ≤ a → a ≤ 1 → 0 ≤ M → δ ≤ |p - a| →
      (∀ r, 0 < r → r ≤ R₀ → 0 ≤ osc r) →
      (∀ ρ R, 0 < ρ → ρ < R → R ≤ R₀ →
        osc ρ ≤ (ρ / R) ^ a * osc R + M * R ^ p) →
      ∀ ρ, 0 < ρ → ρ < R₀ / 2 →
        osc ρ ≤ C * (M + osc R₀) * ρ ^ min a p := by
  intro R₀ p δ hR₀ hp hδ
  have ht1 : (2 : ℝ) ^ (-δ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ht0 : (0 : ℝ) < (2 : ℝ) ^ (-δ) := by positivity
  have h1t : 0 < 1 - (2 : ℝ) ^ (-δ) := by linarith
  have hΛ : (1 : ℝ) ≤ max 1 R₀⁻¹ := le_max_left _ _
  have hK : 0 < 2 / (1 - (2 : ℝ) ^ (-δ)) + 1 := by positivity
  have hRp : 0 < R₀ ^ p := Real.rpow_pos_of_pos hR₀ p
  refine ⟨2 * max 1 R₀⁻¹ * (1 + R₀ ^ p * (2 / (1 - (2 : ℝ) ^ (-δ)) + 1)),
    by positivity, ?_⟩
  intro a M osc ha0 ha1 hM hgap hnn hstep ρ hρ hρ2
  have hm0 : 0 ≤ min a p := le_min ha0 hp.le
  have hm1 : min a p ≤ 1 := (min_le_left _ _).trans ha1
  have hma : min a p ≤ a := min_le_left _ _
  have hmp : min a p ≤ p := min_le_right _ _
  generalize min a p = m at hm0 hm1 hma hmp ⊢
  generalize hKdef : 2 / (1 - (2 : ℝ) ^ (-δ)) + 1 = K at hK ⊢
  have hA : 0 ≤ osc R₀ := hnn R₀ hR₀ le_rfl
  have hρR : ρ ≤ R₀ := by linarith
  obtain ⟨k, hk1, hk2, hint⟩ :=
    section5_iteration_interp R₀ a p M osc hR₀ ha0 hM hnn hstep ρ hρ hρR
  have hRk : ∀ j : ℕ, R₀ / 2 ^ j ≤ R₀ := fun j =>
    div_le_self hR₀.le (one_le_pow₀ (by norm_num))
  have hcase : (2 : ℝ) ^ (m - a) ≤ (2 : ℝ) ^ (-δ) ∨ (2 : ℝ) ^ (m - p) ≤ (2 : ℝ) ^ (-δ) := by
    rcases le_abs'.1 hgap with h | h
    · exact Or.inl (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    · exact Or.inr (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hbound := section5_iteration_seq_bound
    (fun j : ℕ => osc (R₀ / 2 ^ j) * ((2 : ℝ) ^ m) ^ j) (osc R₀)
    (M * R₀ ^ p * (2 : ℝ) ^ m) ((2 : ℝ) ^ (m - a)) ((2 : ℝ) ^ (m - p)) ((2 : ℝ) ^ (-δ))
    (by simp) (fun j => mul_nonneg (hnn _ (by positivity) (hRk j)) (by positivity)) hA
    (by positivity) (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)) (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)) ht1 hcase
    (fun j => section5_iteration_rescaled_step R₀ a p m M osc hR₀ hstep j) k
  have hs1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := Real.one_le_rpow (by norm_num) hm0
  have hs2 : (2 : ℝ) ^ m ≤ 2 := by
    calc (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hm1
      _ = 2 := Real.rpow_one 2
  have hsp : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ p :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hmp
  have hsk : 0 < ((2 : ℝ) ^ m) ^ k := by positivity
  have hinv0 : 0 ≤ (((2 : ℝ) ^ m) ^ k)⁻¹ := by positivity
  have hinv := section5_iteration_inv_pow R₀ ρ m k hR₀ hρ hm0 hm1 hk2
  have hΛm := section5_iteration_inv_rpow_le R₀ m hR₀ hm0 hm1
  have hNn : 0 ≤ M * R₀ ^ p := by positivity
  -- first term
  have hT1 : osc (R₀ / 2 ^ k) ≤
      (osc R₀ + M * R₀ ^ p * (2 : ℝ) ^ m / (1 - (2 : ℝ) ^ (-δ))) * (((2 : ℝ) ^ m) ^ k)⁻¹ := by
    calc osc (R₀ / 2 ^ k) = (osc (R₀ / 2 ^ k) * ((2 : ℝ) ^ m) ^ k) * (((2 : ℝ) ^ m) ^ k)⁻¹ := by
          field_simp
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hinv0
          exact hbound
  have hT2 : M * R₀ ^ p / ((2 : ℝ) ^ p) ^ k ≤ M * R₀ ^ p * (((2 : ℝ) ^ m) ^ k)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ hsk (pow_le_pow_left₀ (by positivity) hsp k)) hNn
  have hc : M * R₀ ^ p * (2 : ℝ) ^ m / (1 - (2 : ℝ) ^ (-δ)) ≤
      M * R₀ ^ p * (2 / (1 - (2 : ℝ) ^ (-δ))) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs2 hNn) h1t.le
  have hX : 0 ≤ R₀ ^ p * K := by positivity
  have hAK : osc R₀ + M * R₀ ^ p * K ≤ (1 + R₀ ^ p * K) * (M + osc R₀) := by
    nlinarith [mul_nonneg hX hA, mul_nonneg hX hM]
  have hKeq : M * R₀ ^ p * K = M * R₀ ^ p * (2 / (1 - (2 : ℝ) ^ (-δ))) + M * R₀ ^ p := by
    rw [← hKdef]; ring
  have hmain : osc ρ ≤ (osc R₀ + M * R₀ ^ p * K) * (((2 : ℝ) ^ m) ^ k)⁻¹ := by
    have h3 : (osc R₀ + M * R₀ ^ p * (2 : ℝ) ^ m / (1 - (2 : ℝ) ^ (-δ))) *
        (((2 : ℝ) ^ m) ^ k)⁻¹ ≤
        (osc R₀ + M * R₀ ^ p * (2 / (1 - (2 : ℝ) ^ (-δ)))) * (((2 : ℝ) ^ m) ^ k)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) hinv0
    have h4 : (osc R₀ + M * R₀ ^ p * K) * (((2 : ℝ) ^ m) ^ k)⁻¹ =
        (osc R₀ + M * R₀ ^ p * (2 / (1 - (2 : ℝ) ^ (-δ)))) * (((2 : ℝ) ^ m) ^ k)⁻¹ +
          M * R₀ ^ p * (((2 : ℝ) ^ m) ^ k)⁻¹ := by
      rw [hKeq]; ring
    linarith
  have hρm : 0 ≤ ρ ^ m := by positivity
  calc osc ρ ≤ (osc R₀ + M * R₀ ^ p * K) * (((2 : ℝ) ^ m) ^ k)⁻¹ := hmain
    _ ≤ ((1 + R₀ ^ p * K) * (M + osc R₀)) * (2 * (ρ ^ m * (R₀ ^ m)⁻¹)) :=
        mul_le_mul hAK hinv hinv0 (by positivity)
    _ ≤ ((1 + R₀ ^ p * K) * (M + osc R₀)) * (2 * (ρ ^ m * max 1 R₀⁻¹)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := mul_le_mul_of_nonneg_left hΛm hρm
        linarith
    _ = 2 * max 1 R₀⁻¹ * (1 + R₀ ^ p * K) * (M + osc R₀) * ρ ^ m := by ring

end PaperFormalization.Internal
