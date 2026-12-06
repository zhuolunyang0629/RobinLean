module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PaperFormalization.Internal.H1GraphStrip
import PaperFormalization.Internal.GraphStripVolume
import PaperFormalization.Internal.OrthonormalVerticalDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A physical bulk estimate above a continuous graph

Apply the scalar graph-strip inequality in orthonormal coordinates. The
vertical derivative is bounded by the physical gradient, and the actual strip
parametrization transports product volume to physical Euclidean volume.
-/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

/-- The graph-boundary square integral is controlled by the physical function and
gradient square integrals over its actual graph strip in orthonormal coordinates. -/
theorem mul_integral_sq_physical_graph_boundary_le_bulk_gradient
    {d n : ℕ}
    (x : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiff ℝ 1 F)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : IsCompact s)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContinuousOn φ s)
    {a : ℝ} (ha : 0 < a) :
    let Ψ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ x + Q.symm (WithLp.toLp 2 (p.1, φ p.1 + p.2))
    let C := s ×ˢ Set.Icc (0 : ℝ) a
    a * (∫ y in s, (F (x + Q.symm (WithLp.toLp 2 (y, φ y)))) ^ 2 ∂volume) ≤
      2 * (∫ z in Ψ '' C, (F z) ^ 2 ∂volume) +
        a ^ 2 * (∫ z in Ψ '' C, ‖gradient F z‖ ^ 2 ∂volume) := by
  let A : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin d)) ℝ).symm.toContinuousLinearMap
  let f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ F (x + A p)
  let S : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun p ↦ (p.1, φ p.1 + p.2)
  let Ψ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ x + Q.symm (WithLp.toLp 2 (p.1, φ p.1 + p.2))
  let C := s ×ˢ Set.Icc (0 : ℝ) a
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ)
  let D : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun p ↦ deriv (fun t ↦ f (p.1, φ p.1 + t)) p.2
  have hf : ContDiff ℝ 1 f := hF.comp (contDiff_const.add A.contDiff)
  have hC : IsCompact C := hs.prod isCompact_Icc
  have hS : ContinuousOn S C := by
    have hφfst : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ φ p.1) C :=
      hφ.comp' continuousOn_fst (fun _ hp ↦ hp.1)
    exact continuousOn_fst.prodMk (hφfst.add continuousOn_snd)
  have hΨ : ContinuousOn Ψ C :=
    continuousOn_const.add (A.continuous.comp_continuousOn' hS)
  have hgradient : Continuous (gradient F) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hF.continuous_fderiv one_ne_zero)
  have hD_eq (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      D p = fderiv ℝ f (S p) ((0 : EuclideanSpace ℝ (Fin d)), 1) := by
    rcases p with ⟨y, t⟩
    exact ((hf.differentiable_one (y, φ y + t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t y).prodMk ((hasDerivAt_id t).const_add (φ y)))).deriv
  have hD_cont : ContinuousOn D C := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        fderiv ℝ f p ((0 : EuclideanSpace ℝ (Fin d)), 1)) :=
      (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hcont.comp_continuousOn' hS).congr (fun p _ ↦ hD_eq p)
  have hD_integrable : IntegrableOn (fun p ↦ (D p) ^ 2) C μ :=
    ContinuousOn.integrableOn_compact hC (hD_cont.pow 2)
  have hgradient_integrable : IntegrableOn (fun p ↦ ‖gradient F (Ψ p)‖ ^ 2) C μ :=
    ContinuousOn.integrableOn_compact hC
      ((hgradient.comp_continuousOn' hΨ).norm.pow 2)
  have hpoint (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      (D p) ^ 2 ≤ ‖gradient F (Ψ p)‖ ^ 2 := by
    have hbound := abs_deriv_orthonormal_vertical_le_norm_gradient x Q
      p.1 (φ p.1) p.2 (hF.differentiable_one (Ψ p))
    change |D p| ≤ ‖gradient F (Ψ p)‖ at hbound
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hbound
  have hmono : (∫ p in C, (D p) ^ 2 ∂μ) ≤
      ∫ p in C, ‖gradient F (Ψ p)‖ ^ 2 ∂μ :=
    integral_mono hD_integrable hgradient_integrable hpoint
  have hbase :=
    mul_integral_sq_graph_boundary_le_integral_sq_add_integral_deriv_sq hf hs hφ ha
  change a * (∫ y in s, (f (y, φ y)) ^ 2 ∂volume) ≤
    2 * (∫ p in C, (F (Ψ p)) ^ 2 ∂μ) +
      a ^ 2 * (∫ p in C, (D p) ^ 2 ∂μ) at hbase
  have hvolumeF : (∫ p in C, (F (Ψ p)) ^ 2 ∂μ) =
      ∫ z in Ψ '' C, (F z) ^ 2 ∂volume :=
    integral_orthonormal_graph_strip_volume x Q hs.measurableSet hφ a (fun z ↦ (F z) ^ 2)
  have hvolumeGradient : (∫ p in C, ‖gradient F (Ψ p)‖ ^ 2 ∂μ) =
      ∫ z in Ψ '' C, ‖gradient F z‖ ^ 2 ∂volume :=
    integral_orthonormal_graph_strip_volume x Q hs.measurableSet hφ a
      (fun z ↦ ‖gradient F z‖ ^ 2)
  change a * (∫ y in s, (f (y, φ y)) ^ 2 ∂volume) ≤
    2 * (∫ z in Ψ '' C, (F z) ^ 2 ∂volume) +
      a ^ 2 * (∫ z in Ψ '' C, ‖gradient F z‖ ^ 2 ∂volume)
  have hbound := hbase.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono (sq_nonneg a)))
  simpa only [hvolumeF, hvolumeGradient] using hbound

end PaperFormalization.Internal

end
