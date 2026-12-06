module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import PaperFormalization.Internal.Section4FlatteningAnchor
public import PaperFormalization.Internal.Section5UHReducedComponents

/-! # STEPW-S (Section 8): geometry of the oddness path

The path `τ ↦ t − ((1−τ) t_j) e_j` from the reflection plane to `t`: its squared norm and the bound of
the flattening derivative in a horizontal direction. -/

set_option autoImplicit false

public section

open MeasureTheory Set Metric
open PaperFormalization PaperFormalization.Section4

namespace PaperFormalization.Internal

theorem section8_odd_path_norm_sq {d : ℕ} (t : EuclideanSpace ℝ (Fin d)) (j : Fin d) (τ : ℝ) :
    ‖t - ((1 - τ) * t j) • (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
      ‖t‖ ^ 2 - (t j) ^ 2 + τ ^ 2 * (t j) ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, inner_smul_right]
  simp [EuclideanSpace.inner_single_right, PiLp.norm_single, mul_pow]
  ring

theorem section8_odd_coord_le {d : ℕ} (t : EuclideanSpace ℝ (Fin d)) (j : Fin d) : |t j| ≤ ‖t‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le t j

theorem section8_odd_DX_horizontal {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (y : EuclideanSpace ℝ (Fin n)) (hy : ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε)
    (w : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖fderiv ℝ (section4FlatteningAnchorX ε h a Q) y (Q.symm (WithLp.toLp 2 (w, (0 : ℝ))))‖ ≤
      (1 + ‖fderiv ℝ (h 0).val (Q y).fst‖ + 2 * ‖fderiv ℝ (h 1).val (Q y).fst‖) * ‖w‖ := by
  have hr0 : 0 ≤ ((Q y).snd + ε) / (2 * ε) := by
    have := (abs_lt.1 hy.2).1; apply div_nonneg <;> linarith
  have hr1 : ((Q y).snd + ε) / (2 * ε) ≤ 1 := by
    have := (abs_lt.1 hy.2).2; rw [div_le_one (by linarith)]; linarith
  have hv : fderiv ℝ (section4FlatteningAnchorX ε h a Q) y (Q.symm (WithLp.toLp 2 (w, (0 : ℝ)))) =
      Q.symm (WithLp.toLp 2 (w,
        fderiv ℝ (h 1).val (Q y).fst w +
        (((Q y).snd + ε) / (2 * ε) *
          (fderiv ℝ (h 0).val (Q y).fst w - fderiv ℝ (h 1).val (Q y).fst w)))) := by
    rw [section5_rd_DX_apply hε hc₁ h hgeom a Q y hy]
    simp
  rw [hv, LinearIsometryEquiv.norm_map]
  refine (section5_rd_prod_norm_le w _).trans ?_
  have e0 := (fderiv ℝ (h 0).val (Q y).fst).le_opNorm w
  have e1 := (fderiv ℝ (h 1).val (Q y).fst).le_opNorm w
  rw [Real.norm_eq_abs] at e0 e1
  have habs : |fderiv ℝ (h 1).val (Q y).fst w +
      (((Q y).snd + ε) / (2 * ε) *
        (fderiv ℝ (h 0).val (Q y).fst w - fderiv ℝ (h 1).val (Q y).fst w))| ≤
      ‖fderiv ℝ (h 0).val (Q y).fst‖ * ‖w‖ + 2 * (‖fderiv ℝ (h 1).val (Q y).fst‖ * ‖w‖) := by
    set r := ((Q y).snd + ε) / (2 * ε)
    have : |fderiv ℝ (h 1).val (Q y).fst w + r *
        (fderiv ℝ (h 0).val (Q y).fst w - fderiv ℝ (h 1).val (Q y).fst w)| ≤
        |fderiv ℝ (h 1).val (Q y).fst w| + r * (|fderiv ℝ (h 0).val (Q y).fst w| +
          |fderiv ℝ (h 1).val (Q y).fst w|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hr0]
      gcongr
      exact abs_sub _ _
    refine this.trans ?_
    have e2 : r * (|fderiv ℝ (h 0).val (Q y).fst w| + |fderiv ℝ (h 1).val (Q y).fst w|) ≤
        (|fderiv ℝ (h 0).val (Q y).fst w| + |fderiv ℝ (h 1).val (Q y).fst w|) :=
      mul_le_of_le_one_left (by positivity) hr1
    linarith
  nlinarith [norm_nonneg w]

theorem section8_odd_Qpath {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (t : EuclideanSpace ℝ (Fin (n - 1))) (z T : ℝ) (e : EuclideanSpace ℝ (Fin (n - 1))) (τ : ℝ) :
    (Q (Q.symm (WithLp.toLp 2 (t - T • e, z)) + τ • Q.symm (WithLp.toLp 2 (T • e, (0 : ℝ))))) =
      WithLp.toLp 2 (t - ((1 - τ) * T) • e, z) := by
  rw [map_add, map_smul, Q.apply_symm_apply, Q.apply_symm_apply, ← WithLp.toLp_smul,
    ← WithLp.toLp_add]
  congr 1
  refine Prod.ext ?_ ?_
  · show (t - T • e) + τ • (T • e) = t - ((1 - τ) * T) • e
    module
  · simp

theorem section8_odd_refl {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (a x : EuclideanSpace ℝ (Fin n)) (j : Fin (n - 1))
    (h0 : (Q (x - a)).fst j = 0) :
    a + Q.symm (WithLp.toLp 2
        ((Q (x - a)).fst - (2 * (Q (x - a)).fst j) •
          (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1))), (Q (x - a)).snd)) = x := by
  rw [h0, mul_zero, zero_smul, sub_zero]
  have : WithLp.toLp 2 ((Q (x - a)).fst, (Q (x - a)).snd) = Q (x - a) := rfl
  rw [this, Q.symm_apply_apply]; abel

end PaperFormalization.Internal

end
