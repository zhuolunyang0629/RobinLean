module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import PaperFormalization.Internal.Section5IterationSeq
public import PaperFormalization.Internal.Section5IterationShiftedRadius
public import PaperFormalization.Internal.Section5IterationShiftedCore

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

theorem section5_shifted_iteration : ∀ (R₀ p δ : ℝ), 0 < R₀ → 0 < p → 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ (a M ε : ℝ) (osc : ℝ → ℝ),
      0 ≤ a → a ≤ 1 → 0 ≤ M → 0 < ε → δ ≤ |p - a| →
      (∀ r, 0 < r → r ≤ R₀ → 0 ≤ osc r) →
      (∀ ρ R, 0 < ρ → ρ < R → R ≤ R₀ →
        osc ρ ≤ ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (a / 2) * osc R + M * R ^ p) →
      ∀ ρ, 0 < ρ → ρ < R₀ / 2 →
        osc ρ ≤ C * (M + osc R₀) * (ε + ρ ^ 2) ^ (min a p / 2) := by
  intro R₀ p δ hR₀ hp hδ
  have ht1 : (2 : ℝ) ^ (-δ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1t : 0 < 1 - (2 : ℝ) ^ (-δ) := by linarith
  have hΛ : (1 : ℝ) ≤ max 1 R₀⁻¹ := le_max_left _ _
  have hK : 0 < 2 / (1 - (2 : ℝ) ^ (-δ)) + 1 := by positivity
  have hRp : 0 < R₀ ^ p := Real.rpow_pos_of_pos hR₀ p
  have hB : 0 < (2 * R₀ ^ 2) ^ (p / 2) := by positivity
  refine ⟨2 * max 1 R₀⁻¹ * (1 + (2 * R₀ ^ 2) ^ (p / 2) * (2 / (1 - (2 : ℝ) ^ (-δ)) + 1)) +
    (1 + R₀ ^ p) * max 1 R₀⁻¹, by positivity, ?_⟩
  intro a M ε osc ha0 ha1 hM hε hgap hnn hstep ρ hρ hρ2
  have hm0 : 0 ≤ min a p := le_min ha0 hp.le
  have hm1 : min a p ≤ 1 := (min_le_left _ _).trans ha1
  have hma : min a p ≤ a := min_le_left _ _
  have hmp : min a p ≤ p := min_le_right _ _
  generalize min a p = m at hm0 hm1 hma hmp ⊢
  generalize hKdef : 2 / (1 - (2 : ℝ) ^ (-δ)) + 1 = K at hK ⊢
  have hA : 0 ≤ osc R₀ := hnn R₀ hR₀ le_rfl
  have hρR : ρ ≤ R₀ := by linarith
  have hqm : 0 ≤ (ε + ρ ^ 2) ^ (m / 2) := by positivity
  have hRm : (R₀ ^ m)⁻¹ ≤ max 1 R₀⁻¹ := section5_iteration_inv_rpow_le R₀ m hR₀ hm0 hm1
  have hlow : R₀ ^ m ≤ (ε + R₀ ^ 2) ^ (m / 2) := by
    rw [← section5_iteration_sq_rpow R₀ m hR₀.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  by_cases hε1 : ε ≤ R₀ ^ 2
  · have hcore := section5_iteration_shifted_core R₀ p δ a m M ε osc hR₀ hδ hε hp hM hm0 hm1
      hma hmp ha0 hgap hnn hstep ρ hρ hρR
    rw [hKdef] at hcore
    have hq₀ : 0 < ε + R₀ ^ 2 := by positivity
    have hN : (ε + R₀ ^ 2) ^ (p / 2) ≤ (2 * R₀ ^ 2) ^ (p / 2) :=
      Real.rpow_le_rpow hq₀.le (by linarith) (by linarith)
    have hinv : ((ε + R₀ ^ 2) ^ (m / 2))⁻¹ ≤ max 1 R₀⁻¹ :=
      (inv_anti₀ (by positivity) hlow).trans hRm
    have hX : 0 ≤ (2 * R₀ ^ 2) ^ (p / 2) * K := by positivity
    have hAK : osc R₀ + M * (ε + R₀ ^ 2) ^ (p / 2) * K ≤
        (1 + (2 * R₀ ^ 2) ^ (p / 2) * K) * (M + osc R₀) := by
      have : M * (ε + R₀ ^ 2) ^ (p / 2) * K ≤ M * (2 * R₀ ^ 2) ^ (p / 2) * K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hM) hK.le
      linarith [mul_nonneg hX hA]
    have hsum : 0 ≤ (1 + R₀ ^ p) * max 1 R₀⁻¹ * ((M + osc R₀) * (ε + ρ ^ 2) ^ (m / 2)) := by
      positivity
    calc osc ρ ≤ 2 * (osc R₀ + M * (ε + R₀ ^ 2) ^ (p / 2) * K) *
          (((ε + R₀ ^ 2) ^ (m / 2))⁻¹ * (ε + ρ ^ 2) ^ (m / 2)) := hcore
      _ ≤ 2 * ((1 + (2 * R₀ ^ 2) ^ (p / 2) * K) * (M + osc R₀)) *
          (max 1 R₀⁻¹ * (ε + ρ ^ 2) ^ (m / 2)) := by
        apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hinv hqm) (by positivity)
        positivity
      _ ≤ _ := by linarith [hsum]
  · rw [not_le] at hε1
    have hρR' : ρ < R₀ := by linarith
    have h := hstep ρ R₀ hρ hρR' le_rfl
    have hr : ((ε + ρ ^ 2) / (ε + R₀ ^ 2)) ^ (a / 2) ≤ 1 := by
      apply Real.rpow_le_one (by positivity) _ (by linarith)
      rw [div_le_one (by positivity)]
      linarith [mul_self_le_mul_self hρ.le hρR'.le]
    have h2 : ((ε + ρ ^ 2) / (ε + R₀ ^ 2)) ^ (a / 2) * osc R₀ ≤ osc R₀ :=
      mul_le_of_le_one_left hA hr
    have h3 : 1 ≤ max 1 R₀⁻¹ * (ε + ρ ^ 2) ^ (m / 2) := by
      have hlow2 : R₀ ^ m ≤ (ε + ρ ^ 2) ^ (m / 2) := by
        rw [← section5_iteration_sq_rpow R₀ m hR₀.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith [sq_nonneg ρ]) (by linarith)
      have hpos : 0 < R₀ ^ m := by positivity
      have : 1 ≤ max 1 R₀⁻¹ * R₀ ^ m := by
        have := mul_le_mul_of_nonneg_right hRm hpos.le
        rwa [inv_mul_cancel₀ hpos.ne'] at this
      linarith [mul_le_mul_of_nonneg_left hlow2 (by linarith : (0 : ℝ) ≤ max 1 R₀⁻¹)]
    have h4 : osc ρ ≤ (1 + R₀ ^ p) * (M + osc R₀) := by
      have : 0 ≤ M * R₀ ^ p := by positivity
      linarith [mul_nonneg hRp.le hA]
    have hMA : 0 ≤ M + osc R₀ := by linarith
    have hfirst : 0 ≤ 2 * max 1 R₀⁻¹ * (1 + (2 * R₀ ^ 2) ^ (p / 2) * K) *
        ((M + osc R₀) * (ε + ρ ^ 2) ^ (m / 2)) := by positivity
    calc osc ρ ≤ (1 + R₀ ^ p) * (M + osc R₀) := h4
      _ ≤ (1 + R₀ ^ p) * (M + osc R₀) * (max 1 R₀⁻¹ * (ε + ρ ^ 2) ^ (m / 2)) := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (1 + R₀ ^ p) * (M + osc R₀))
        linarith
      _ ≤ _ := by
        have e : (2 * max 1 R₀⁻¹ * (1 + (2 * R₀ ^ 2) ^ (p / 2) * K) + (1 + R₀ ^ p) * max 1 R₀⁻¹) *
            (M + osc R₀) * (ε + ρ ^ 2) ^ (m / 2) =
            (1 + R₀ ^ p) * (M + osc R₀) * (max 1 R₀⁻¹ * (ε + ρ ^ 2) ^ (m / 2)) +
            2 * max 1 R₀⁻¹ * (1 + (2 * R₀ ^ 2) ^ (p / 2) * K) *
              ((M + osc R₀) * (ε + ρ ^ 2) ^ (m / 2)) := by ring
        linarith [e, hfirst]

end PaperFormalization.Internal
