module

public import PaperFormalization.Internal.Section5LinftyBoundData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # I01 Powers -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The root density factor cancels the small-epsilon singularity with a
uniform integrable radial majorant. -/
theorem section5_linfty_i01_root_weight_bound
    (ε r s p : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (hp : 2 < p) :
    (ε + r ^ 2) ^ (1 / p - s) ≤ 2 * r ^ (2 / p - 1) := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hb : 0 < ε + r ^ 2 := add_pos_of_pos_of_nonneg hε (sq_nonneg r)
  have hb2 : ε + r ^ 2 ≤ 2 := by nlinarith only [hε1, hr, hr1]
  have he : 1 / p - 1 / 2 ≤ 0 := by
    have := (div_lt_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)).2
      (show (1 : ℝ) * 2 < 1 * p by simpa only [one_mul] using hp)
    linarith only [this]
  have he1 : 0 ≤ 1 / 2 - s := by linarith only [hs1]
  calc
    (ε + r ^ 2) ^ (1 / p - s) =
        (ε + r ^ 2) ^ (1 / p - 1 / 2) * (ε + r ^ 2) ^ (1 / 2 - s) := by
      rw [← Real.rpow_add hb]
      congr 1
      ring
    _ ≤ (r ^ 2) ^ (1 / p - 1 / 2) * (2 : ℝ) ^ (1 / 2 - s) :=
      mul_le_mul (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr)
        (le_add_of_nonneg_left hε.le) he)
        (Real.rpow_le_rpow hb.le hb2 he1) (Real.rpow_nonneg hb.le _) (by positivity)
    _ ≤ (r ^ 2) ^ (1 / p - 1 / 2) * 2 := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (sq_nonneg r) _)
      calc
        (2 : ℝ) ^ (1 / 2 - s) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hs])
        _ = 2 := Real.rpow_one _
    _ = 2 * r ^ (2 / p - 1) := by
      rw [← Real.rpow_natCast_mul hr.le]
      rw [mul_comm]
      congr 1
      ring

/-- Select an exponent above the weighted dimension for both source terms.
The selection precedes epsilon, gamma and s. -/
theorem section5_linfty_i01_exists_data_exponent
    (d : ℕ) (hd : 2 ≤ d) (σ : ℝ) (hσ : 0 < σ) :
    ∃ p : ℝ, (d : ℝ) + 2 < p ∧
      0 < (d : ℝ) + (σ - 1 + 2 / p) * p ∧
      0 < (d : ℝ) + (σ - 1 - 1 + 2 / (p / 2)) * (p / 2) := by
  let D : ℝ := d + 2
  let t : ℝ := min (1 : ℝ) (σ / 2)
  have ht : 0 < t := lt_min zero_lt_one (half_pos hσ)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htσ : t ≤ σ / 2 := min_le_right _ _
  let p : ℝ := D * (1 + t / 2)
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 0 < D := by dsimp only [D]; linarith only [hdR]
  have hpD : D < p := by
    dsimp only [p]
    nlinarith only [mul_pos hD ht]
  have hp : 0 < p := hD.trans hpD
  have hσp : t * D < σ * p := by
    have htd : t * D < σ * D := mul_lt_mul_of_pos_right (by linarith only [htσ, hσ]) hD
    exact htd.trans_le (mul_le_mul_of_nonneg_left hpD.le hσ.le)
  have hpeq : p = D + D * t / 2 := by dsimp only [p]; ring
  refine ⟨p, hpD, ?_, ?_⟩
  · have heq : (d : ℝ) + (σ - 1 + 2 / p) * p = D + σ * p - p := by
      dsimp only [D]
      field_simp
      ring
    rw [heq]
    nlinarith only [hσp, hpeq, mul_pos hD ht]
  · have heq : (d : ℝ) + (σ - 1 - 1 + 2 / (p / 2)) * (p / 2) =
        D + σ * p / 2 - p := by
      dsimp only [D]
      field_simp
      ring
    rw [heq]
    nlinarith only [hσp, hpeq, mul_pos hD ht]

/-- The effective-dimension exponent makes both forcing measure powers
strictly superlinear after the Sobolev norm is raised to q. -/
theorem section5_linfty_i01_iteration_exponents
    (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (hp : (d : ℝ) + 2 < p) :
    let q : ℝ := 2 + 4 / (d : ℝ)
    let α : ℝ := 1 / 2 - 1 / p
    let β : ℝ := 1 - 2 / p - 1 / q
    2 < q ∧ 1 / q < α ∧ 0 < β - α ∧ 0 < q * α - 1 := by
  intro q α β
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hD : 0 < (d : ℝ) + 2 := by positivity
  have hp0 : 0 < p := hD.trans hp
  have hq2 : 2 < q := by dsimp only [q]; linarith only [div_pos (by norm_num : (0 : ℝ) < 4) hd0]
  have hq0 : 0 < q := lt_trans (by norm_num) hq2
  have hinv : 1 / p < 1 / ((d : ℝ) + 2) := one_div_lt_one_div_of_lt hD hp
  have hqinv : 1 / q = 1 / 2 - 1 / ((d : ℝ) + 2) := by
    dsimp only [q]
    field_simp
    ring
  have hα : 1 / q < α := by
    dsimp only [α]
    rw [hqinv]
    linarith only [hinv]
  refine ⟨hq2, hα, ?_, ?_⟩
  · have heq : β - α = 1 / ((d : ℝ) + 2) - 1 / p := by
      dsimp only [α, β]
      rw [hqinv]
      ring
    rw [heq]
    exact sub_pos.mpr hinv
  · have hm := mul_lt_mul_of_pos_left hα hq0
    rw [show q * (1 / q) = 1 by field_simp] at hm
    linarith only [hm]

end PaperFormalization.Internal

end
