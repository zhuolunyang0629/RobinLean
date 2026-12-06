module

public import PaperFormalization.Internal.Section3TraceFibreC1Anchor
public import PaperFormalization.Internal.Section4TraceFibreCoordinates

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# C¹ trace fibres: coordinates

Fibre formulas for `section4FlatteningMap ε (h 0) (h 1) a Q` (C¹ port of the anchor-map fibre
formulas of `Section4TraceFibreCoordinates`).
-/

set_option autoImplicit false

public section

open MeasureTheory Filter Set
open scoped Topology ContDiff NNReal ENNReal
open PaperFormalization.Section3

namespace PaperFormalization.Internal

theorem section3C1FlatteningMap_fibre {n : ℕ} (ε : ℝ)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (t : Section4FlatteningE (n - 1)) (z : ℝ) :
    section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 (t, z))) =
      a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + h 1 t +
          (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))) := by
  simp only [section4FlatteningMap, section4FlatteningDelta, Q.apply_symm_apply,
    WithLp.toLp_fst, WithLp.toLp_snd, mul_div_assoc]

theorem section3C1FlatteningMap_top {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (t : Section4FlatteningE (n - 1)) :
    section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 (t, ε))) =
      a + Q.symm (WithLp.toLp 2 (t, ε / 2 + h 0 t)) := by
  rw [section3C1FlatteningMap_fibre]
  have hheight : -ε / 2 + h 1 t +
      (ε + h 0 t - h 1 t) * (ε + ε) / (2 * ε) = ε / 2 + h 0 t := by
    field_simp [ne_of_gt hε]
    ring
  rw [hheight]

theorem section3C1FlatteningMap_bottom {n : ℕ} (ε : ℝ)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (t : Section4FlatteningE (n - 1)) :
    section4FlatteningMap ε (h 0) (h 1) a Q (Q.symm (WithLp.toLp 2 (t, -ε))) =
      a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + h 1 t)) := by
  rw [section3C1FlatteningMap_fibre]
  simp only [neg_add_cancel, mul_zero, zero_div, add_zero]

theorem continuous_section3C1FlatteningMap_fibre {n : ℕ} (ε : ℝ)
    (h : Fin 2 → EuclideanSpace ℝ (Fin (n - 1)) → ℝ)
    (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (t : Section4FlatteningE (n - 1)) :
    Continuous (fun z => section4FlatteningMap ε (h 0) (h 1) a Q
      (Q.symm (WithLp.toLp 2 (t, z)))) := by
  simp_rw [section3C1FlatteningMap_fibre]
  exact continuous_const.add (Q.symm.continuous.comp
    ((WithLp.prod_continuous_toLp 2 _ _).comp
      (continuous_const.prodMk
        (continuous_const.add ((continuous_const.mul
          (continuous_id.add continuous_const)).div_const (2 * ε))))))

end PaperFormalization.Internal
