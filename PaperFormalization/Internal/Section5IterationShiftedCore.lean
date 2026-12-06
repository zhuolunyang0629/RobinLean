module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import PaperFormalization.Internal.Section5IterationSeq
public import PaperFormalization.Internal.Section5IterationShiftedRadius

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

theorem section5_iteration_shifted_core (R₀ p δ a m M ε : ℝ) (osc : ℝ → ℝ)
    (hR₀ : 0 < R₀) (hδ : 0 < δ) (hε : 0 < ε) (hp : 0 < p) (hM : 0 ≤ M)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hma : m ≤ a) (hmp : m ≤ p) (ha0 : 0 ≤ a)
    (hgap : δ ≤ |p - a|) (hnn : ∀ r : ℝ, 0 < r → r ≤ R₀ → 0 ≤ osc r)
    (hstep : ∀ ρ R : ℝ, 0 < ρ → ρ < R → R ≤ R₀ →
      osc ρ ≤ ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (a / 2) * osc R + M * R ^ p)
    (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R₀) :
    osc ρ ≤ 2 * (osc R₀ + M * (ε + R₀ ^ 2) ^ (p / 2) *
        (2 / (1 - (2 : ℝ) ^ (-δ)) + 1)) *
      (((ε + R₀ ^ 2) ^ (m / 2))⁻¹ * (ε + ρ ^ 2) ^ (m / 2)) := by
  have ht1 : (2 : ℝ) ^ (-δ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ht0 : (0 : ℝ) < (2 : ℝ) ^ (-δ) := by positivity
  have h1t : 0 < 1 - (2 : ℝ) ^ (-δ) := by linarith
  have hq₀ : 0 < ε + R₀ ^ 2 := by positivity
  have hq : 0 < ε + ρ ^ 2 := by positivity
  have hA : 0 ≤ osc R₀ := hnn R₀ hR₀ le_rfl
  obtain ⟨k, hk1, hk2, hkε, hint⟩ :=
    section5_iteration_shifted_interp R₀ ε a p M osc hR₀ hε ha0 hM hp.le hnn hstep ρ hρ hρR
  have hvalid : ∀ j : ℕ, j ≤ k → ε < (ε + R₀ ^ 2) / 4 ^ j := fun j hj =>
    lt_of_lt_of_le hkε (div_le_div_of_nonneg_left hq₀.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj))
  have hcase : (2 : ℝ) ^ (m - a) ≤ (2 : ℝ) ^ (-δ) ∨ (2 : ℝ) ^ (m - p) ≤ (2 : ℝ) ^ (-δ) := by
    rcases le_abs'.1 hgap with h | h
    · exact Or.inl (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    · exact Or.inr (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, ∀ j, y j = if j ≤ k then
      osc (section5IterationRadius (ε + R₀ ^ 2) ε j) * ((2 : ℝ) ^ m) ^ j else 0 :=
    ⟨fun j => if j ≤ k then
      osc (section5IterationRadius (ε + R₀ ^ 2) ε j) * ((2 : ℝ) ^ m) ^ j else 0, fun j => rfl⟩
  have hynn : ∀ j, 0 ≤ y j := by
    intro j
    rw [hy]
    split_ifs
    · exact mul_nonneg (hnn _ (section5_iteration_radius_pos _ ε j (hvalid j (by assumption)))
        (section5_iteration_radius_le R₀ ε j hR₀ hε)) (by positivity)
    · exact le_rfl
  have hy0 : y 0 ≤ osc R₀ := by
    rw [hy]; simp [section5_iteration_radius_zero R₀ ε hR₀]
  have hrec : ∀ j : ℕ, y (j + 1) ≤ (2 : ℝ) ^ (m - a) * y j +
      (M * (ε + R₀ ^ 2) ^ (p / 2) * (2 : ℝ) ^ m) * ((2 : ℝ) ^ (m - p)) ^ j := by
    intro j
    by_cases hj1 : j + 1 ≤ k
    · have hj0 : j ≤ k := by omega
      rw [hy, hy, if_pos hj1, if_pos hj0]
      exact section5_iteration_rescale a p m _ _ _ j
        (section5_iteration_shifted_step R₀ ε a p M osc hR₀ hε hM hp.le hstep j
          (hvalid _ hj1))
    · rw [hy (j + 1), if_neg hj1]
      exact add_nonneg (mul_nonneg (by positivity) (hynn j)) (by positivity)
  have hbound := section5_iteration_seq_bound y (osc R₀)
    (M * (ε + R₀ ^ 2) ^ (p / 2) * (2 : ℝ) ^ m) ((2 : ℝ) ^ (m - a)) ((2 : ℝ) ^ (m - p))
    ((2 : ℝ) ^ (-δ)) hy0 hynn hA (by positivity) (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)) (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)) ht1 hcase hrec k
  rw [hy k, if_pos le_rfl] at hbound
  have hs2 : (2 : ℝ) ^ m ≤ 2 := by
    calc (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hm1
      _ = 2 := Real.rpow_one 2
  have hsp : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ p :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hmp
  have hsk : 0 < ((2 : ℝ) ^ m) ^ k := by positivity
  have hinv0 : 0 ≤ (((2 : ℝ) ^ m) ^ k)⁻¹ := by positivity
  have hinv := section5_iteration_shifted_inv_pow _ _ m k hq₀ hq hm0 hm1 hk2
  have hNn : 0 ≤ M * (ε + R₀ ^ 2) ^ (p / 2) := by positivity
  have hT1 : osc (section5IterationRadius (ε + R₀ ^ 2) ε k) ≤
      (osc R₀ + M * (ε + R₀ ^ 2) ^ (p / 2) * (2 : ℝ) ^ m / (1 - (2 : ℝ) ^ (-δ))) *
        (((2 : ℝ) ^ m) ^ k)⁻¹ := by
    calc osc (section5IterationRadius (ε + R₀ ^ 2) ε k) =
          (osc (section5IterationRadius (ε + R₀ ^ 2) ε k) * ((2 : ℝ) ^ m) ^ k) *
            (((2 : ℝ) ^ m) ^ k)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hbound hinv0
  have hT2 : M * (ε + R₀ ^ 2) ^ (p / 2) / ((2 : ℝ) ^ p) ^ k ≤
      M * (ε + R₀ ^ 2) ^ (p / 2) * (((2 : ℝ) ^ m) ^ k)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ hsk (pow_le_pow_left₀ (by positivity) hsp k)) hNn
  have hc : M * (ε + R₀ ^ 2) ^ (p / 2) * (2 : ℝ) ^ m / (1 - (2 : ℝ) ^ (-δ)) ≤
      M * (ε + R₀ ^ 2) ^ (p / 2) * (2 / (1 - (2 : ℝ) ^ (-δ))) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 hNn) h1t.le
  have hmain : osc ρ ≤ (osc R₀ + M * (ε + R₀ ^ 2) ^ (p / 2) *
      (2 / (1 - (2 : ℝ) ^ (-δ)) + 1)) * (((2 : ℝ) ^ m) ^ k)⁻¹ := by
    have h3 : (osc R₀ + M * (ε + R₀ ^ 2) ^ (p / 2) * (2 : ℝ) ^ m / (1 - (2 : ℝ) ^ (-δ))) *
        (((2 : ℝ) ^ m) ^ k)⁻¹ ≤
        (osc R₀ + M * (ε + R₀ ^ 2) ^ (p / 2) * (2 / (1 - (2 : ℝ) ^ (-δ)))) *
          (((2 : ℝ) ^ m) ^ k)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) hinv0
    have h4 : (osc R₀ + M * (ε + R₀ ^ 2) ^ (p / 2) * (2 / (1 - (2 : ℝ) ^ (-δ)) + 1)) *
        (((2 : ℝ) ^ m) ^ k)⁻¹ =
        (osc R₀ + M * (ε + R₀ ^ 2) ^ (p / 2) * (2 / (1 - (2 : ℝ) ^ (-δ)))) *
          (((2 : ℝ) ^ m) ^ k)⁻¹ + M * (ε + R₀ ^ 2) ^ (p / 2) * (((2 : ℝ) ^ m) ^ k)⁻¹ := by
      ring
    linarith
  have hKnn : 0 ≤ osc R₀ + M * (ε + R₀ ^ 2) ^ (p / 2) * (2 / (1 - (2 : ℝ) ^ (-δ)) + 1) := by
    positivity
  calc osc ρ ≤ _ := hmain
    _ ≤ (osc R₀ + M * (ε + R₀ ^ 2) ^ (p / 2) * (2 / (1 - (2 : ℝ) ^ (-δ)) + 1)) *
        (2 * ((ε + ρ ^ 2) ^ (m / 2) * (((ε + R₀ ^ 2) ^ (m / 2))⁻¹))) :=
        mul_le_mul_of_nonneg_left hinv hKnn
    _ = _ := by ring

end PaperFormalization.Internal
