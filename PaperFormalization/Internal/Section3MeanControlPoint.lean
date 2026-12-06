module

public import PaperFormalization.Internal.Section3MeanControlTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.DefEqTransformations

/-! # Section 3 mean control: pointwise calculus on fibre slices

Part of the proof of `section3_mean_control`.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PaperFormalization.Internal

open PaperFormalization.Section3

theorem section3MC_test_grad {n : ℕ} (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {φ : E (n - 1) → ℝ} (hφ : ContDiff ℝ ∞ φ) (x G : E n) :
    fderiv ℝ (fun x => φ (Q (x - a)).fst) x G =
      ∑ j, fderiv ℝ φ (Q (x - a)).fst (EuclideanSpace.single j 1) *
        inner ℝ G (Q.symm (WithLp.toLp 2 (EuclideanSpace.single j 1, 0))) := by
  rw [section4Reduced_test_fderiv a Q hφ x G]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (n - 1)) ℝ).sum_repr (Q G).fst]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, mul_comm]
  congr 1
  rw [← Q.inner_map_map, Q.apply_symm_apply, WithLp.prod_inner_apply]
  simp [EuclideanSpace.inner_single_right]

theorem section3MC_vertical_flux {n : ℕ} {ε R c₁ c₂ : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → E (n - 1) → ℝ)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂ h)
    (hC1 : ContDiffOn ℝ 1 (h 0) (Metric.ball 0 R) ∧ ContDiffOn ℝ 1 (h 1) (Metric.ball 0 R))
    (a : E n) (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {y : E n} (hy : y ∈ section4FlatteningY Q ε R) (q : E n) :
    (Q (ContinuousLinearMap.adjoint
      (fderiv ℝ (section4FlatteningMap ε (h 0) (h 1) a Q) y) q)).snd =
      (ε + h 0 (Q y).fst - h 1 (Q y).fst) / (2 * ε) *
        inner ℝ q (Q.symm (WithLp.toLp 2 (0, 1))) := by
  rw [section3C1FlatteningMap_fderiv hε hc₁ (h 0) (h 1) hC1.1 hC1.2
    (section3C1_geometry_pair h hgeom) a Q hy]
  have key : ∀ w : E n, (Q w).snd =
      inner ℝ (Q w) (WithLp.toLp 2 ((0 : E (n - 1)), (1 : ℝ))) := by
    intro w
    rw [WithLp.prod_inner_apply]
    simp
    try rfl
  have hh := section4Reduced_adjoint_pair ε (h 0) (h 1) Q y q 0 1
  rw [key (ContinuousLinearMap.adjoint (section4FlatteningMapDerivative ε (h 0) (h 1) Q y) q),
    hh, ← Q.inner_map_map q, Q.apply_symm_apply, ← key q]
  simp only [inner_zero_right, map_zero, sub_zero, zero_add, mul_one, add_zero,
    section4FlatteningDelta]
  ring

/-- Chain rule along a fibre slice of the flattening. -/
theorem section3MC_slice_deriv {n : ℕ} (ε z : ℝ) (h : Fin 2 → E (n - 1) → ℝ) (a : E n)
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) {t : E (n - 1)}
    (h0d : DifferentiableAt ℝ (h 0) t) (h1d : DifferentiableAt ℝ (h 1) t)
    {v : E n → ℝ}
    (hv : DifferentiableAt ℝ v (a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))))) (w : E (n - 1)) :
    fderiv ℝ (fun t => v (a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))))) t w =
      fderiv ℝ v (a + Q.symm (WithLp.toLp 2
        (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))))
          (Q.symm (WithLp.toLp 2 (w, 0))) +
      (fderiv ℝ (h 1) t w + (fderiv ℝ (h 0) t w - fderiv ℝ (h 1) t w) * ((z + ε) / (2 * ε))) *
        fderiv ℝ v (a + Q.symm (WithLp.toLp 2
          (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))))
            (Q.symm (WithLp.toLp 2 (0, 1))) := by
  let L : E (n - 1) × ℝ →L[ℝ] E n :=
    Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (E (n - 1)) ℝ).symm.toContinuousLinearMap
  have hL (p : E (n - 1) × ℝ) : L p = Q.symm (WithLp.toLp 2 p) := rfl
  let ζ : E (n - 1) → ℝ := fun t => -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε)
  let Dζ : E (n - 1) →L[ℝ] ℝ :=
    fderiv ℝ (h 1) t + ((z + ε) / (2 * ε)) • (fderiv ℝ (h 0) t - fderiv ℝ (h 1) t)
  have hζfun : ζ = fun t => -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * ((z + ε) / (2 * ε)) := by
    funext t
    simp only [ζ]
    ring
  have hζ : HasFDerivAt ζ Dζ t := by
    rw [hζfun]
    have h01 := HasFDerivAt.mul_const (HasFDerivAt.sub (HasFDerivAt.add (hasFDerivAt_const ε t)
      h0d.hasFDerivAt) h1d.hasFDerivAt) ((z + ε) / (2 * ε))
    have := HasFDerivAt.add (HasFDerivAt.add (hasFDerivAt_const (-ε / 2) t) h1d.hasFDerivAt) h01
    convert this using 1
    ext w
    simp [Dζ]
    try ring
  have hX : HasFDerivAt (fun t => a + L (t, ζ t))
      (L.comp ((ContinuousLinearMap.id ℝ (E (n - 1))).prod Dζ)) t := by
    have := (L.hasFDerivAt.comp t ((hasFDerivAt_id t).prodMk hζ)).const_add a
    simpa using this
  have hcomp := (hv.hasFDerivAt.comp t hX).fderiv
  change fderiv ℝ (v ∘ fun t => a + L (t, ζ t)) t w = _
  rw [hcomp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, hL]
  have hsplit : WithLp.toLp 2 (w, Dζ w) =
      WithLp.toLp 2 (w, (0 : ℝ)) + Dζ w • WithLp.toLp 2 ((0 : E (n - 1)), (1 : ℝ)) := by
    rw [← WithLp.toLp_smul, ← WithLp.toLp_add]
    congr 1
    simp
  rw [hsplit, map_add, map_smul, map_add, map_smul, smul_eq_mul]
  have hDζw : Dζ w = fderiv ℝ (h 1) t w +
      (fderiv ℝ (h 0) t w - fderiv ℝ (h 1) t w) * ((z + ε) / (2 * ε)) := by
    simp only [Dζ, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, smul_eq_mul]
    ring
  rw [hDζw]

/-- The fibre map over a slice is C¹ on the tangential ball. -/
theorem section3MC_fibre_contDiffOn {n : ℕ} {ε R c₁ c₂ : ℝ} (z : ℝ)
    (h : Fin 2 → E (n - 1) → ℝ) (hgeom : section3_graph_geometry R c₁ c₂ h) (a : E n)
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) :
    ContDiffOn ℝ 1 (fun t => a + Q.symm (WithLp.toLp 2
      (t, -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε)))) (Metric.ball 0 R) := by
  have hC1 := section3C1_graph_contDiffOn h hgeom
  let L : E (n - 1) × ℝ →L[ℝ] E n :=
    Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (E (n - 1)) ℝ).symm.toContinuousLinearMap
  have hζ : ContDiffOn ℝ 1 (fun t => -ε / 2 + h 1 t + (ε + h 0 t - h 1 t) * (z + ε) / (2 * ε))
      (Metric.ball 0 R) :=
    (contDiffOn_const.add hC1.2).add
      ((((contDiffOn_const.add hC1.1).sub hC1.2).mul contDiffOn_const).div_const _)
  exact (contDiffOn_const (c := a)).add (L.contDiff.comp_contDiffOn (contDiffOn_id.prodMk hζ))

end PaperFormalization.Internal
