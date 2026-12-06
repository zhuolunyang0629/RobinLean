module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Support
public import PaperFormalization.Internal.Section5UHStatementsA3B
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import PaperFormalization.Internal.Section4FlatteningDerivative
public import PaperFormalization.Internal.Section4FlatteningAnchor

/-! # Section 5 reduced data bounds (Lemma 5.5): Components lemmas -/

set_option autoImplicit false

public section

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff
open PaperFormalization PaperFormalization.Section4 PaperFormalization.Sobolev

namespace PaperFormalization.Internal

theorem section5_rd_snd_adjoint {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin n)) :
    (Q (ContinuousLinearMap.adjoint A ξ)).snd =
      inner ℝ ξ (A (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))) := by
  have h : (Q (ContinuousLinearMap.adjoint A ξ)).snd =
      inner ℝ (Q (ContinuousLinearMap.adjoint A ξ))
        (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))) := by
    simp [WithLp.prod_inner_apply]
  have h2 := Q.inner_map_map (ContinuousLinearMap.adjoint A ξ)
    (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ))))
  rw [Q.apply_symm_apply] at h2
  rw [h, h2, ContinuousLinearMap.adjoint_inner_left]

theorem section5_rd_fst_adjoint_norm_le {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin n))
    (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ w : EuclideanSpace ℝ (Fin (n - 1)),
      ‖A (Q.symm (WithLp.toLp 2 (w, (0 : ℝ))))‖ ≤ K * ‖w‖) :
    ‖(Q (ContinuousLinearMap.adjoint A ξ)).fst‖ ≤ K * ‖ξ‖ := by
  set w := (Q (ContinuousLinearMap.adjoint A ξ)).fst with hw
  have h : inner ℝ w w = inner ℝ ξ (A (Q.symm (WithLp.toLp 2 (w, (0 : ℝ))))) := by
    have e1 : inner ℝ w w = inner ℝ (Q (ContinuousLinearMap.adjoint A ξ))
        (WithLp.toLp 2 (w, (0 : ℝ))) := by
      simp [WithLp.prod_inner_apply, hw]
    have h2 := Q.inner_map_map (ContinuousLinearMap.adjoint A ξ)
      (Q.symm (WithLp.toLp 2 (w, (0 : ℝ))))
    rw [Q.apply_symm_apply] at h2
    rw [e1, h2, ContinuousLinearMap.adjoint_inner_left]
  rw [real_inner_self_eq_norm_sq] at h
  have h3 : ‖w‖ ^ 2 ≤ ‖ξ‖ * (K * ‖w‖) :=
    h ▸ (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hK w) (norm_nonneg _))
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hpos
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right (by nlinarith) hpos

theorem section5_rd_DX_apply {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (y : EuclideanSpace ℝ (Fin n)) (hy : ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (section4FlatteningAnchorX ε h a Q) y v =
      Q.symm (WithLp.toLp 2 ((Q v).fst,
        fderiv ℝ (h 1).val (Q y).fst (Q v).fst +
        ((ε + (h 0).val (Q y).fst - (h 1).val (Q y).fst) * ((2 * ε)⁻¹ * (Q v).snd) +
          ((Q y).snd + ε) / (2 * ε) *
            (fderiv ℝ (h 0).val (Q y).fst (Q v).fst - fderiv ℝ (h 1).val (Q y).fst (Q v).fst)))) := by
  have hgeom' : Section3.section3_graph_geometry R c₁ c₂
      (section4FlatteningPair (h 0).val (h 1).val) := by
    rw [section4FlatteningPair_eq_graphValues]; exact hgeom
  rw [← section4FlatteningMap_eq_anchorX,
    section4FlatteningMap_fderiv hε hc₁ (h 0).val (h 1).val (h 0).property (h 1).property hgeom' a Q hy]
  simp [section4FlatteningMapDerivative, section4FlatteningDelta]

theorem section5_rd_prod_norm_le {n : ℕ} (w : EuclideanSpace ℝ (Fin (n - 1))) (c : ℝ) :
    ‖(WithLp.toLp 2 (w, c) : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))‖ ≤ ‖w‖ + |c| := by
  rw [WithLp.prod_norm_eq_of_L2]
  show Real.sqrt (‖w‖ ^ 2 + ‖c‖ ^ 2) ≤ _
  rw [Real.norm_eq_abs]
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  nlinarith [norm_nonneg w, abs_nonneg c]

theorem section5_rd_prod_norm_vertical {n : ℕ} (c : ℝ) :
    ‖(WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), c) : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))‖ = |c| := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp
  exact Real.sqrt_sq_eq_abs c

theorem section5_rd_comp_bounds {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : Section3.section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    (y : EuclideanSpace ℝ (Fin n)) (hy : ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    |(Q (ContinuousLinearMap.adjoint (fderiv ℝ (section4FlatteningAnchorX ε h a Q) y) ξ)).snd| ≤
      (|ε + (h 0).val (Q y).fst - (h 1).val (Q y).fst| / (2 * ε)) * ‖ξ‖ ∧
    ‖(Q (ContinuousLinearMap.adjoint (fderiv ℝ (section4FlatteningAnchorX ε h a Q) y) ξ)).fst‖ ≤
      (1 + ‖fderiv ℝ (h 0).val (Q y).fst‖ + 2 * ‖fderiv ℝ (h 1).val (Q y).fst‖) * ‖ξ‖ := by
  set A := fderiv ℝ (section4FlatteningAnchorX ε h a Q) y with hA
  have hr0 : 0 ≤ ((Q y).snd + ε) / (2 * ε) := by
    have := (abs_lt.1 hy.2).1; apply div_nonneg <;> linarith
  have hr1 : ((Q y).snd + ε) / (2 * ε) ≤ 1 := by
    have := (abs_lt.1 hy.2).2; rw [div_le_one (by linarith)]; linarith
  constructor
  · rw [section5_rd_snd_adjoint]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    gcongr
    have hv : A (Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))), (1 : ℝ)))) =
        Q.symm (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (n - 1))),
          (ε + (h 0).val (Q y).fst - (h 1).val (Q y).fst) * (2 * ε)⁻¹)) := by
      rw [hA, section5_rd_DX_apply hε hc₁ h hgeom a Q y hy]
      simp
    rw [hv, LinearIsometryEquiv.norm_map, section5_rd_prod_norm_vertical, abs_mul,
      abs_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < 2 * ε)), div_eq_mul_inv]
  · refine section5_rd_fst_adjoint_norm_le Q A ξ _ (by positivity) ?_
    intro w
    have hv : A (Q.symm (WithLp.toLp 2 (w, (0 : ℝ)))) = Q.symm (WithLp.toLp 2 (w,
        fderiv ℝ (h 1).val (Q y).fst w +
        (((Q y).snd + ε) / (2 * ε) *
          (fderiv ℝ (h 0).val (Q y).fst w - fderiv ℝ (h 1).val (Q y).fst w)))) := by
      rw [hA, section5_rd_DX_apply hε hc₁ h hgeom a Q y hy]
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

end PaperFormalization.Internal
