module

public import PaperFormalization.Internal.Section5AffineBridgeGreen
public import PaperFormalization.Frozen.Section3GapSet
public import PaperFormalization.Frozen.Section3Graph
public import PaperFormalization.Frozen.Section3GraphGeometry
public import PaperFormalization.Frozen.Section4C2Graph
public import PaperFormalization.Internal.GapDomainData
public import PaperFormalization.Internal.Section4FibreMeasure
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Weak Green on the gap, in chart coordinates

Transport of the product-coordinate formula to the frozen gap set.
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal Interval
open PaperFormalization
open PaperFormalization.Section3 PaperFormalization.Section4

namespace PaperFormalization.Internal

/-- Gauss-Green on the gap domain for a constant vector field in chart coordinates: the face
contributions carry the outward normal weights `(-∇h₀·b + bₙ)` and `(∇h₁·b - bₙ)`. -/
theorem section5AffineBridge_green_gap {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁)
    (h : Fin 2 → section4C2Graph (n - 1) R)
    (hgeom : section3_graph_geometry R c₁ c₂ (fun i => (h i).val))
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψw : ∀ x : EuclideanSpace ℝ (Fin n), ‖(Q (x - a)).fst‖ = R → ψ x = 0)
    (b : EuclideanSpace ℝ (Fin (n - 1))) (bn : ℝ) :
    ∫ x in section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R,
        fderiv ℝ ψ x (Q.symm (WithLp.toLp 2 (b, bn))) =
      (∫ t in ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        (bn - fderiv ℝ (h 0).val t b) *
          ψ (a + Q.symm (WithLp.toLp 2 (t, ε / 2 + (h 0).val t)))) +
      ∫ t in ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
        (fderiv ℝ (h 1).val t b - bn) *
          ψ (a + Q.symm (WithLp.toLp 2 (t, -ε / 2 + (h 1).val t))) := by
  classical
  let Λ : EuclideanSpace ℝ (Fin (n - 1)) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.toContinuousLinearMap
  have hΛ : ∀ p, Λ p = Q.symm (WithLp.toLp 2 p) := fun p => rfl
  let P : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → ℝ := fun p => ψ (a + Λ p)
  have hPc : ContDiff ℝ 1 P := hψ.comp (contDiff_const.add Λ.contDiff)
  have hPd : ∀ p v, fderiv ℝ P p v = fderiv ℝ ψ (a + Λ p) (Λ v) := fun p v => by
    have h1 : HasFDerivAt (fun p => a + Λ p) Λ p := Λ.hasFDerivAt.const_add a
    have h2 := (hψ.differentiable one_ne_zero (a + Λ p)).hasFDerivAt.comp p h1
    have h3 : fderiv ℝ P p = (fderiv ℝ ψ (a + Λ p)).comp Λ := h2.fderiv
    rw [h3]; rfl
  let lo : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => -ε / 2 + (h 1).val t
  let hi : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun t => ε / 2 + (h 0).val t
  have hlo : ContDiffOn ℝ 1 lo (ball 0 R) :=
    contDiffOn_const.add ((h 1).property.of_le (by norm_num))
  have hhi : ContDiffOn ℝ 1 hi (ball 0 R) :=
    contDiffOn_const.add ((h 0).property.of_le (by norm_num))
  have hflo : ∀ t, fderiv ℝ lo t = fderiv ℝ (h 1).val t := fun t => fderiv_const_add _
  have hfhi : ∀ t, fderiv ℝ hi t = fderiv ℝ (h 0).val t := fun t => fderiv_const_add _
  have hbd := section3_graph_sup_bounds hgeom
  have hM : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      |lo t| ≤ ε / 2 + max c₂ 0 ∧ |hi t| ≤ ε / 2 + max c₂ 0 := by
    intro t ht
    have h0 := abs_le.mp (hbd 0 ht).1
    have h1 := abs_le.mp (hbd 1 ht).1
    constructor <;> rw [abs_le] <;> constructor <;> simp only [lo, hi] <;> linarith
  have hL : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R,
      ‖fderiv ℝ lo t‖ ≤ max c₂ 0 ∧ ‖fderiv ℝ hi t‖ ≤ max c₂ 0 := fun t ht => by
    rw [hflo, hfhi]; exact ⟨(hbd 1 ht).2, (hbd 0 ht).2⟩
  have hlt : ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R, lo t < hi t := by
    intro t ht
    have := section3_graph_gap_lower_bound (ε := ε) hc₁.le hgeom ht
    simp only [lo, hi]; linarith
  have hwall : ∀ t : EuclideanSpace ℝ (Fin (n - 1)), ‖t‖ = R → ∀ s, P (t, s) = 0 := by
    intro t ht s
    apply hψw
    simp [hΛ, ht]
  have key := section5AffineBridge_slab_green (M := ε / 2 + max c₂ 0) (C := max c₂ 0) hR hPc hlo
    hhi hM hL hlt hwall b bn
  set S : Set (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :=
    {p | ‖p.1‖ < R ∧ lo p.1 < p.2 ∧ p.2 < hi p.1} with hS
  have hSW : section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R =
      (fun x => x - a) ⁻¹' ((fibreCoordinateEquiv Q) ⁻¹' S) := by
    ext x
    simp only [section3GapSet, mem_univ, true_and, mem_setOf_eq, mem_preimage,
      fibreCoordinateEquiv_apply, hS, lo, hi, sub_zero]
    constructor
    · rintro ⟨h1, h2, h3, -⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3, h1⟩
  have hint : ∫ x in section3GapSet Set.univ a Q ε R (fun i => (h i).val) 0 R,
        fderiv ℝ ψ x (Q.symm (WithLp.toLp 2 (b, bn))) =
      ∫ p in S, fderiv ℝ P p (b, bn) := by
    rw [hSW]
    have e1 := (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin n))) a
      ).setIntegral_preimage_emb (measurableEmbedding_subRight a)
      (fun y => fderiv ℝ ψ (y + a) (Q.symm (WithLp.toLp 2 (b, bn)))) ((fibreCoordinateEquiv Q) ⁻¹' S)
    simp only [sub_add_cancel] at e1
    rw [e1]
    refine Eq.trans ?_ (integral_fibreCoordinateEquiv Q (s := S) (fun p => fderiv ℝ P p (b, bn)))
    congr 1
    funext y
    rw [hPd]
    have : Λ (fibreCoordinateEquiv Q y) = y := by
      have e : WithLp.toLp 2 ((Q y).fst, (Q y).snd) = Q y := rfl
      show Q.symm (WithLp.toLp 2 ((Q y).fst, (Q y).snd)) = y
      rw [e, Q.symm_apply_apply]
    rw [this, add_comm]
    rfl
  rw [hint, key]
  simp only [P, Λ, hfhi, hflo, hlo, hhi]
  rfl

end PaperFormalization.Internal
