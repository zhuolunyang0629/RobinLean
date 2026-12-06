module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic
public import PaperFormalization.Internal.Section5IterationDyadic

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- Radius `ρ_j` with `ε + ρ_j² = q₀ / 4^j`. -/
noncomputable def section5IterationRadius (q₀ ε : ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (q₀ / 4 ^ j - ε)

theorem section5_iteration_four_pow (j : ℕ) (s : ℝ) :
    ((4 : ℝ) ^ j) ^ (s / 2) = ((2 : ℝ) ^ s) ^ j := by
  have h : (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h, ← Real.rpow_natCast ((2 : ℝ) ^ j) 2, ← Real.rpow_mul (by positivity)]
  have h2 : ((2 : ℕ) : ℝ) * (s / 2) = s := by push_cast; ring
  rw [h2, section5_iteration_pow_pow]

theorem section5_iteration_sq_rpow (R m : ℝ) (hR : 0 ≤ R) : (R ^ 2) ^ (m / 2) = R ^ m := by
  rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR]
  congr 1; push_cast; ring

theorem section5_iteration_radius_sq (q₀ ε : ℝ) (j : ℕ) (hj : ε < q₀ / 4 ^ j) :
    section5IterationRadius q₀ ε j ^ 2 = q₀ / 4 ^ j - ε :=
  Real.sq_sqrt (by linarith)

theorem section5_iteration_radius_pos (q₀ ε : ℝ) (j : ℕ) (hj : ε < q₀ / 4 ^ j) :
    0 < section5IterationRadius q₀ ε j :=
  Real.sqrt_pos.2 (by linarith)

theorem section5_iteration_radius_le (R₀ ε : ℝ) (j : ℕ) (hR₀ : 0 < R₀) (hε : 0 < ε) :
    section5IterationRadius (ε + R₀ ^ 2) ε j ≤ R₀ := by
  unfold section5IterationRadius
  refine Real.sqrt_le_iff.2 ⟨hR₀.le, ?_⟩
  have := div_le_self (by positivity : 0 ≤ ε + R₀ ^ 2)
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := j))
  linarith

theorem section5_iteration_radius_zero (R₀ ε : ℝ) (hR₀ : 0 < R₀) :
    section5IterationRadius (ε + R₀ ^ 2) ε 0 = R₀ := by
  unfold section5IterationRadius
  rw [pow_zero, div_one, add_sub_cancel_left, Real.sqrt_sq hR₀.le]

theorem section5_iteration_radius_pow (q₀ ε p : ℝ) (j : ℕ) (hq₀ : 0 ≤ q₀) (hε : 0 < ε)
    (hp : 0 ≤ p) :
    section5IterationRadius q₀ ε j ^ p ≤ q₀ ^ (p / 2) / ((2 : ℝ) ^ p) ^ j := by
  have hx0 : 0 ≤ q₀ / 4 ^ j := by positivity
  have h1 : section5IterationRadius q₀ ε j ≤ Real.sqrt (q₀ / 4 ^ j) :=
    Real.sqrt_le_sqrt (by linarith)
  calc section5IterationRadius q₀ ε j ^ p ≤ (Real.sqrt (q₀ / 4 ^ j)) ^ p :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _) h1 hp
    _ = (q₀ / 4 ^ j) ^ (p / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0]; congr 1; ring
    _ = q₀ ^ (p / 2) / ((2 : ℝ) ^ p) ^ j := by
        rw [Real.div_rpow hq₀ (by positivity), section5_iteration_four_pow]

theorem section5_iteration_shifted_step (R₀ ε a p M : ℝ) (osc : ℝ → ℝ) (hR₀ : 0 < R₀)
    (hε : 0 < ε) (hM : 0 ≤ M) (hp : 0 ≤ p)
    (hstep : ∀ ρ R : ℝ, 0 < ρ → ρ < R → R ≤ R₀ →
      osc ρ ≤ ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (a / 2) * osc R + M * R ^ p)
    (j : ℕ) (hj : ε < (ε + R₀ ^ 2) / 4 ^ (j + 1)) :
    osc (section5IterationRadius (ε + R₀ ^ 2) ε (j + 1)) ≤
      ((2 : ℝ) ^ a)⁻¹ * osc (section5IterationRadius (ε + R₀ ^ 2) ε j) +
        M * (ε + R₀ ^ 2) ^ (p / 2) / ((2 : ℝ) ^ p) ^ j := by
  have hq₀ : 0 < ε + R₀ ^ 2 := by positivity
  have h4 : (0 : ℝ) < 4 ^ j := by positivity
  have h4' : (4 : ℝ) ^ j < 4 ^ (j + 1) := by
    rw [pow_succ]; nlinarith
  have hj0 : ε < (ε + R₀ ^ 2) / 4 ^ j := by
    have := div_lt_div_of_pos_left hq₀ h4 h4'
    linarith
  have hp1 := section5_iteration_radius_pos _ ε (j + 1) hj
  have hsq1 := section5_iteration_radius_sq _ ε (j + 1) hj
  have hsq0 := section5_iteration_radius_sq _ ε j hj0
  have hlt : section5IterationRadius (ε + R₀ ^ 2) ε (j + 1) <
      section5IterationRadius (ε + R₀ ^ 2) ε j := by
    unfold section5IterationRadius
    apply Real.sqrt_lt_sqrt (by linarith)
    have := div_lt_div_of_pos_left hq₀ h4 h4'
    linarith
  have h := hstep _ _ hp1 hlt (section5_iteration_radius_le R₀ ε j hR₀ hε)
  have e1 : ε + section5IterationRadius (ε + R₀ ^ 2) ε (j + 1) ^ 2 =
      (ε + R₀ ^ 2) / 4 ^ (j + 1) := by rw [hsq1]; ring
  have e0 : ε + section5IterationRadius (ε + R₀ ^ 2) ε j ^ 2 = (ε + R₀ ^ 2) / 4 ^ j := by
    rw [hsq0]; ring
  have hratio : ((ε + section5IterationRadius (ε + R₀ ^ 2) ε (j + 1) ^ 2) /
      (ε + section5IterationRadius (ε + R₀ ^ 2) ε j ^ 2)) ^ (a / 2) = ((2 : ℝ) ^ a)⁻¹ := by
    rw [e1, e0]
    have : (ε + R₀ ^ 2) / 4 ^ (j + 1) / ((ε + R₀ ^ 2) / 4 ^ j) = ((4 : ℝ) ^ 1)⁻¹ := by
      rw [pow_one, pow_succ (4 : ℝ) j]; field_simp
    rw [this, Real.inv_rpow (by positivity), section5_iteration_four_pow 1 a, pow_one]
  rw [hratio] at h
  have hb := mul_le_mul_of_nonneg_left
    (section5_iteration_radius_pow (ε + R₀ ^ 2) ε p j hq₀.le hε hp) hM
  rw [← mul_div_assoc] at hb
  linarith

theorem section5_iteration_shifted_interp (R₀ ε a p M : ℝ) (osc : ℝ → ℝ) (hR₀ : 0 < R₀)
    (hε : 0 < ε) (ha : 0 ≤ a) (hM : 0 ≤ M) (hp : 0 ≤ p)
    (hnn : ∀ r : ℝ, 0 < r → r ≤ R₀ → 0 ≤ osc r)
    (hstep : ∀ ρ R : ℝ, 0 < ρ → ρ < R → R ≤ R₀ →
      osc ρ ≤ ((ε + ρ ^ 2) / (ε + R ^ 2)) ^ (a / 2) * osc R + M * R ^ p)
    (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R₀) :
    ∃ k : ℕ, (4 : ℝ) ^ k ≤ (ε + R₀ ^ 2) / (ε + ρ ^ 2) ∧
      (ε + R₀ ^ 2) / (ε + ρ ^ 2) < 4 ^ (k + 1) ∧ ε < (ε + R₀ ^ 2) / 4 ^ k ∧
      osc ρ ≤ osc (section5IterationRadius (ε + R₀ ^ 2) ε k) +
        M * (ε + R₀ ^ 2) ^ (p / 2) / ((2 : ℝ) ^ p) ^ k := by
  have hq : 0 < ε + ρ ^ 2 := by positivity
  have hq₀ : 0 < ε + R₀ ^ 2 := by positivity
  have hρ2 : ρ ^ 2 ≤ R₀ ^ 2 := by nlinarith
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := (ε + R₀ ^ 2) / (ε + ρ ^ 2)) (y := (4 : ℝ))
    (by rw [le_div_iff₀ hq]; linarith) (by norm_num)
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have hkq : ε + ρ ^ 2 ≤ (ε + R₀ ^ 2) / 4 ^ k := by
    rw [le_div_iff₀ h4]; rw [le_div_iff₀ hq] at hk1; linarith
  have hkε : ε < (ε + R₀ ^ 2) / 4 ^ k := by nlinarith
  refine ⟨k, hk1, hk2, hkε, ?_⟩
  have hrp := section5_iteration_radius_pos _ ε k hkε
  have hrsq := section5_iteration_radius_sq _ ε k hkε
  have hrle := section5_iteration_radius_le R₀ ε k hR₀ hε
  have hρr : ρ ≤ section5IterationRadius (ε + R₀ ^ 2) ε k := by
    unfold section5IterationRadius
    rw [Real.le_sqrt' hρ]; linarith
  have hpow := mul_le_mul_of_nonneg_left
    (section5_iteration_radius_pow (ε + R₀ ^ 2) ε p k hq₀.le hε hp) hM
  rw [← mul_div_assoc] at hpow
  have hnnr := hnn _ hrp hrle
  have hMp : 0 ≤ M * (ε + R₀ ^ 2) ^ (p / 2) / ((2 : ℝ) ^ p) ^ k := by positivity
  rcases hρr.lt_or_eq with hlt | heq
  · have h := hstep ρ _ hρ hlt hrle
    have hr : ((ε + ρ ^ 2) / (ε + section5IterationRadius (ε + R₀ ^ 2) ε k ^ 2)) ^ (a / 2) ≤ 1 := by
      apply Real.rpow_le_one (by positivity) _ (by linarith)
      rw [div_le_one (by positivity)]
      nlinarith
    have : ((ε + ρ ^ 2) / (ε + section5IterationRadius (ε + R₀ ^ 2) ε k ^ 2)) ^ (a / 2) *
        osc (section5IterationRadius (ε + R₀ ^ 2) ε k) ≤
        osc (section5IterationRadius (ε + R₀ ^ 2) ε k) := by nlinarith
    linarith
  · rw [← heq]; linarith

theorem section5_iteration_shifted_inv_pow (q₀ q m : ℝ) (k : ℕ) (hq₀ : 0 < q₀) (hq : 0 < q)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hk : q₀ / q < 4 ^ (k + 1)) :
    (((2 : ℝ) ^ m) ^ k)⁻¹ ≤ 2 * (q ^ (m / 2) * (q₀ ^ (m / 2))⁻¹) := by
  have h4k : (0 : ℝ) < 4 ^ k := by positivity
  have hk' : q₀ / (4 * q) ≤ 4 ^ k := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hq, pow_succ] at hk; linarith
  have h1 : (q₀ / (4 * q)) ^ (m / 2) ≤ ((4 : ℝ) ^ k) ^ (m / 2) :=
    Real.rpow_le_rpow (by positivity) hk' (by linarith)
  rw [section5_iteration_four_pow] at h1
  have h4m : (4 : ℝ) ^ (m / 2) = (2 : ℝ) ^ m := by
    have := section5_iteration_four_pow 1 m
    simpa using this
  have h2 : (q₀ / (4 * q)) ^ (m / 2) = q₀ ^ (m / 2) / (2 ^ m * q ^ (m / 2)) := by
    rw [Real.div_rpow hq₀.le (by positivity), Real.mul_rpow (by norm_num) hq.le, h4m]
  rw [h2] at h1
  have h3 : (2 : ℝ) ^ m ≤ 2 := by
    calc (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hm1
      _ = 2 := Real.rpow_one 2
  have hpos : 0 < q₀ ^ (m / 2) / (2 ^ m * q ^ (m / 2)) := by positivity
  calc (((2 : ℝ) ^ m) ^ k)⁻¹ ≤ (q₀ ^ (m / 2) / (2 ^ m * q ^ (m / 2)))⁻¹ := inv_anti₀ hpos h1
    _ = 2 ^ m * (q ^ (m / 2) * (q₀ ^ (m / 2))⁻¹) := by
        rw [inv_div]; field_simp
    _ ≤ 2 * (q ^ (m / 2) * (q₀ ^ (m / 2))⁻¹) := by
        apply mul_le_mul_of_nonneg_right h3; positivity

theorem section5_iteration_rescale (a p m N x0 x1 : ℝ) (k : ℕ)
    (h : x1 ≤ ((2 : ℝ) ^ a)⁻¹ * x0 + N / ((2 : ℝ) ^ p) ^ k) :
    x1 * ((2 : ℝ) ^ m) ^ (k + 1) ≤
      (2 : ℝ) ^ (m - a) * (x0 * ((2 : ℝ) ^ m) ^ k) +
        (N * (2 : ℝ) ^ m) * ((2 : ℝ) ^ (m - p)) ^ k := by
  have hs : (0 : ℝ) < ((2 : ℝ) ^ m) ^ (k + 1) := by positivity
  have h1 := mul_le_mul_of_nonneg_right h hs.le
  refine h1.trans (le_of_eq ?_)
  rw [Real.rpow_sub (by norm_num), Real.rpow_sub (by norm_num), div_pow]
  have : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have : (0 : ℝ) < ((2 : ℝ) ^ p) ^ k := by positivity
  field_simp
  ring

end PaperFormalization.Internal
