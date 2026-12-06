module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Lemma 5.3 for `0 < ε ≤ 1`, `d = 1`: the vector-data exponent -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- A forcing exponent `p > d + 2` for which the weighted vector forcing lies in `L^p(ν)`; valid for every `d ≥ 1`. -/
theorem section5_linfty_i01_exists_vector_data_exponent
    (d : ℕ) (hd : 1 ≤ d) (σ : ℝ) (hσ : 0 < σ) :
    ∃ p : ℝ, (d : ℝ) + 2 < p ∧
      0 < (d : ℝ) + (σ - 1 + 2 / p) * p := by
  let D : ℝ := d + 2
  let t : ℝ := min (1 : ℝ) (σ / 2)
  have ht : 0 < t := lt_min zero_lt_one (half_pos hσ)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htσ : t ≤ σ / 2 := min_le_right _ _
  let p : ℝ := D * (1 + t / 2)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 0 < D := by dsimp only [D]; linarith only [hdR]
  have hpD : D < p := by
    dsimp only [p]
    nlinarith only [mul_pos hD ht]
  have hp : 0 < p := hD.trans hpD
  have hσp : t * D < σ * p := by
    have htd : t * D < σ * D := mul_lt_mul_of_pos_right (by linarith only [htσ, hσ]) hD
    exact htd.trans_le (mul_le_mul_of_nonneg_left hpD.le hσ.le)
  have hpeq : p = D + D * t / 2 := by dsimp only [p]; ring
  refine ⟨p, hpD, ?_⟩
  · have heq : (d : ℝ) + (σ - 1 + 2 / p) * p = D + σ * p - p := by
      dsimp only [D]
      field_simp
      ring
    rw [heq]
    nlinarith only [hσp, hpeq, mul_pos hD ht]

end PaperFormalization.Internal

end
