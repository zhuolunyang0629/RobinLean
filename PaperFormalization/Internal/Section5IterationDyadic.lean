module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

theorem section5_iteration_pow_pow (p : ℝ) (k : ℕ) :
    ((2 : ℝ) ^ k) ^ p = ((2 : ℝ) ^ p) ^ k := by
  rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num), mul_comm]

theorem section5_iteration_dyadic_step (R₀ a p M : ℝ) (osc : ℝ → ℝ) (hR₀ : 0 < R₀)
    (hstep : ∀ ρ R : ℝ, 0 < ρ → ρ < R → R ≤ R₀ →
      osc ρ ≤ (ρ / R) ^ a * osc R + M * R ^ p) (k : ℕ) :
    osc (R₀ / 2 ^ (k + 1)) ≤
      ((2 : ℝ) ^ a)⁻¹ * osc (R₀ / 2 ^ k) + M * R₀ ^ p / ((2 : ℝ) ^ p) ^ k := by
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hlt : R₀ / 2 ^ (k + 1) < R₀ / 2 ^ k := by
    apply div_lt_div_of_pos_left hR₀ h2k
    rw [pow_succ]; nlinarith
  have hle : R₀ / 2 ^ k ≤ R₀ := div_le_self hR₀.le (one_le_pow₀ (by norm_num))
  have h := hstep _ _ (by positivity) hlt hle
  have hratio : (R₀ / 2 ^ (k + 1)) / (R₀ / 2 ^ k) = (2 : ℝ)⁻¹ := by
    rw [pow_succ]; field_simp
  rw [hratio, Real.inv_rpow (by norm_num), Real.div_rpow hR₀.le h2k.le,
    section5_iteration_pow_pow] at h
  rw [mul_div_assoc]
  exact h

theorem section5_iteration_interp (R₀ a p M : ℝ) (osc : ℝ → ℝ) (hR₀ : 0 < R₀)
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hnn : ∀ r : ℝ, 0 < r → r ≤ R₀ → 0 ≤ osc r)
    (hstep : ∀ ρ R : ℝ, 0 < ρ → ρ < R → R ≤ R₀ →
      osc ρ ≤ (ρ / R) ^ a * osc R + M * R ^ p) (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R₀) :
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ R₀ / ρ ∧ R₀ / ρ < 2 ^ (k + 1) ∧
      osc ρ ≤ osc (R₀ / 2 ^ k) + M * R₀ ^ p / ((2 : ℝ) ^ p) ^ k := by
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := R₀ / ρ) (y := (2 : ℝ))
    (by rw [le_div_iff₀ hρ]; linarith) (by norm_num)
  refine ⟨k, hk1, hk2, ?_⟩
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hρk : ρ ≤ R₀ / 2 ^ k := by
    rw [le_div_iff₀ h2k]; rw [le_div_iff₀ hρ] at hk1; linarith
  have hRk : R₀ / 2 ^ k ≤ R₀ := div_le_self hR₀.le (one_le_pow₀ (by norm_num))
  have hpow : M * (R₀ / 2 ^ k) ^ p = M * R₀ ^ p / ((2 : ℝ) ^ p) ^ k := by
    rw [Real.div_rpow hR₀.le h2k.le, section5_iteration_pow_pow, mul_div_assoc]
  have hnn' := hnn _ (by positivity) hRk
  have hMp : 0 ≤ M * (R₀ / 2 ^ k) ^ p := mul_nonneg hM (by positivity)
  rcases hρk.lt_or_eq with hlt | heq
  · have h := hstep ρ _ hρ hlt hRk
    have hr : (ρ / (R₀ / 2 ^ k)) ^ a ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).2 hlt.le) ha
    have : (ρ / (R₀ / 2 ^ k)) ^ a * osc (R₀ / 2 ^ k) ≤ osc (R₀ / 2 ^ k) := by
      nlinarith
    rw [← hpow]; linarith
  · rw [← hpow, heq]; linarith

theorem section5_iteration_inv_pow (R₀ ρ m : ℝ) (k : ℕ) (hR₀ : 0 < R₀) (hρ : 0 < ρ)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hk : R₀ / ρ < 2 ^ (k + 1)) :
    (((2 : ℝ) ^ m) ^ k)⁻¹ ≤ 2 * (ρ ^ m * (R₀ ^ m)⁻¹) := by
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hk' : R₀ / (2 * ρ) ≤ 2 ^ k := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hρ, pow_succ] at hk; linarith
  have h1 : (R₀ / (2 * ρ)) ^ m ≤ ((2 : ℝ) ^ k) ^ m :=
    Real.rpow_le_rpow (by positivity) hk' hm0
  rw [section5_iteration_pow_pow] at h1
  have h2 : (R₀ / (2 * ρ)) ^ m = R₀ ^ m / (2 ^ m * ρ ^ m) := by
    rw [Real.div_rpow hR₀.le (by positivity), Real.mul_rpow (by norm_num) hρ.le]
  rw [h2] at h1
  have h3 : (2 : ℝ) ^ m ≤ 2 := by
    calc (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hm1
      _ = 2 := Real.rpow_one 2
  have hpos : 0 < R₀ ^ m / (2 ^ m * ρ ^ m) := by positivity
  calc (((2 : ℝ) ^ m) ^ k)⁻¹ ≤ (R₀ ^ m / (2 ^ m * ρ ^ m))⁻¹ := inv_anti₀ hpos h1
    _ = 2 ^ m * (ρ ^ m * (R₀ ^ m)⁻¹) := by
        rw [inv_div]; field_simp
    _ ≤ 2 * (ρ ^ m * (R₀ ^ m)⁻¹) := by
        apply mul_le_mul_of_nonneg_right h3; positivity

theorem section5_iteration_rescaled_step (R₀ a p m M : ℝ) (osc : ℝ → ℝ) (hR₀ : 0 < R₀)
    (hstep : ∀ ρ R : ℝ, 0 < ρ → ρ < R → R ≤ R₀ →
      osc ρ ≤ (ρ / R) ^ a * osc R + M * R ^ p) (k : ℕ) :
    osc (R₀ / 2 ^ (k + 1)) * ((2 : ℝ) ^ m) ^ (k + 1) ≤
      (2 : ℝ) ^ (m - a) * (osc (R₀ / 2 ^ k) * ((2 : ℝ) ^ m) ^ k) +
        (M * R₀ ^ p * (2 : ℝ) ^ m) * ((2 : ℝ) ^ (m - p)) ^ k := by
  have h := section5_iteration_dyadic_step R₀ a p M osc hR₀ hstep k
  have hs : (0 : ℝ) < ((2 : ℝ) ^ m) ^ (k + 1) := by positivity
  have h1 := mul_le_mul_of_nonneg_right h hs.le
  refine h1.trans (le_of_eq ?_)
  rw [Real.rpow_sub (by norm_num), Real.rpow_sub (by norm_num), div_pow]
  have : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have : (0 : ℝ) < ((2 : ℝ) ^ p) ^ k := by positivity
  field_simp
  ring

end PaperFormalization.Internal
