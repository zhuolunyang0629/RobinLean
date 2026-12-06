module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperFormalization.Internal.EulerParameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positive scalar residual of the active radial power barrier

This scalar estimate derives the exponent range and quadratic identity from
the literal characteristic root. It does not assert an operator computation,
an ODE solution, or a comparison principle.
-/

set_option autoImplicit false

public section

namespace PaperFormalization.Internal

/-- The unscaled active power barrier has a strictly positive scalar residual
beyond twice the square root of epsilon, in every dimension at least two. -/
theorem radial_power_barrier_residual_pos
    (n : ℕ) (hn : 2 ≤ n) (γ ε r : ℝ) (hγ : 1 < γ) (hε : 0 < ε)
    (hr : 2 * Real.sqrt ε < r) :
    let α : ℝ :=
      (-((n : ℝ) - 1) +
        Real.sqrt (((n : ℝ) - 1) ^ 2 +
          4 * ((n : ℝ) - 2 + 2 / γ))) / 2
    0 < -2 * ε * (α - 1 / γ) * Real.rpow r (α - 2) / (ε + r ^ 2) +
      (((n : ℝ) - 2) / r ^ 2 + (2 / γ) / (ε + r ^ 2)) *
        Real.rpow (2 * Real.sqrt ε) α := by
  let α : ℝ :=
    (-((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) ^ 2 +
        4 * ((n : ℝ) - 2 + 2 / γ))) / 2
  let s : ℝ := 2 * Real.sqrt ε
  let K : ℝ := Real.rpow s α
  let P : ℝ := Real.rpow r (α - 2)
  let N : ℝ := (n : ℝ) - 2 + 2 / γ
  let d : ℝ := ε + r ^ 2
  let q : ℝ := ((n : ℝ) - 2) / r ^ 2 + (2 / γ) / d
  change 0 < -2 * ε * (α - 1 / γ) * P / d + q * K
  have hα : 0 < α ∧ α < 1 ∧
      α ^ 2 + ((n : ℝ) - 1) * α = (n : ℝ) - 2 + 2 / γ :=
    alpha_pos_lt_one_and_quadratic n hn γ hγ
  obtain ⟨hαpos, hαlt, hαeq⟩ := hα
  have hnR : (2 : ℝ) ≤ (n : ℝ) := (Nat.cast_le (α := ℝ)).2 hn
  have hγpos : 0 < γ := zero_lt_one.trans hγ
  have hs : 0 < s := mul_pos (by norm_num) (Real.sqrt_pos.mpr hε)
  have hsr : s < r := hr
  have hrpos : 0 < r := hs.trans hsr
  have hK : 0 < K := Real.rpow_pos_of_pos hs α
  have hP : 0 < P := Real.rpow_pos_of_pos hrpos (α - 2)
  have hd : 0 < d := add_pos_of_pos_of_nonneg hε (sq_nonneg r)
  have hsq : s ^ 2 = 4 * ε := by
    dsimp only [s]
    rw [mul_pow, Real.sq_sqrt hε.le]
    norm_num
  have hN : N = α * (α + (n : ℝ) - 1) := by
    dsimp only [N]
    rw [← hαeq]
    ring
  have hNlt : α < N := by
    rw [hN]
    have hfactor : 1 < α + (n : ℝ) - 1 := by linarith only [hnR, hαpos]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hfactor hαpos
  have hspow : Real.rpow s (α - 2) = K / s ^ 2 := by
    dsimp only [K]
    simpa only [Real.rpow_eq_pow, Nat.cast_ofNat] using
      Real.rpow_sub_natCast hs.ne' α 2
  have hEs : ε * Real.rpow s (α - 2) = K / 4 := by
    rw [hspow, hsq]
    calc
      ε * (K / (4 * ε)) = (ε * K) / (ε * 4) := by
        rw [← mul_div_assoc, mul_comm (4 : ℝ) ε]
      _ = K / 4 := mul_div_mul_left K 4 hε.ne'
  have hpow_le : P ≤ Real.rpow s (α - 2) := by
    dsimp only [P]
    have hexp : α - 2 ≤ 0 := by linarith only [hαlt]
    simpa only [Real.rpow_eq_pow] using
      Real.rpow_le_rpow_of_nonpos hs hsr.le hexp
  have hE : ε * P ≤ K / 4 :=
    (mul_le_mul_of_nonneg_left hpow_le hε.le).trans_eq hEs
  have hqd_eq : q * d = N + ((n : ℝ) - 2) * ε / r ^ 2 := by
    dsimp only [q, d, N]
    field_simp [hrpos.ne', hγpos.ne', (show ε + r ^ 2 ≠ 0 from hd.ne')]
    ring
  have hqd : N ≤ q * d := by
    rw [hqd_eq]
    exact le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hnR) hε.le) (sq_nonneg r))
  have hbase : (N - α / 2) * K ≤ (-2 * α) * (ε * P) + N * K := by
    calc
      (N - α / 2) * K = (-2 * α) * (K / 4) + N * K := by ring
      _ ≤ (-2 * α) * (ε * P) + N * K := by
        have hmul := mul_le_mul_of_nonpos_left hE
          (by linarith only [hαpos] : (-2 : ℝ) * α ≤ 0)
        linarith only [hmul]
  have hcorrection : 0 ≤ (2 * ε * (1 / γ)) * P :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hε.le) (one_div_pos.mpr hγpos).le) hP.le
  have hfirst : (-2 * α) * (ε * P) ≤ -2 * ε * (α - 1 / γ) * P := by
    calc
      (-2 * α) * (ε * P) ≤ (-2 * α) * (ε * P) + (2 * ε * (1 / γ)) * P :=
        le_add_of_nonneg_right hcorrection
      _ = -2 * ε * (α - 1 / γ) * P := by ring
  have hnum : 0 < -2 * ε * (α - 1 / γ) * P + (q * d) * K :=
    lt_of_lt_of_le
      (mul_pos (by linarith only [hNlt, hαpos] : 0 < N - α / 2) hK)
      (hbase.trans (add_le_add hfirst (mul_le_mul_of_nonneg_right hqd hK.le)))
  have hres : -2 * ε * (α - 1 / γ) * P / d + q * K =
      (-2 * ε * (α - 1 / γ) * P + (q * d) * K) / d := by
    field_simp [hd.ne', hγpos.ne']
  rw [hres]
  exact div_pos hnum hd

end PaperFormalization.Internal
