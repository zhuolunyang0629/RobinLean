module

public import PaperFormalization.Internal.Section4ReducedEquationAlgebra
public import PaperFormalization.Internal.Section4FlatteningAnchor
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Section 4: volume

Tangential tests of the local Robin relation and exact normalized fibre averages.
-/

set_option autoImplicit false

public section

open MeasureTheory Set
open scoped NNReal ENNReal ContDiff BigOperators

namespace PaperFormalization.Internal

theorem section4Reduced_test_fderiv {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (x q : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (fun x => ψ (Q (x - a)).fst) x) q =
      (fderiv ℝ ψ (Q (x - a)).fst) (Q q).fst := by
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    (WithLp.fstL 2 ℝ _ _).comp Q.toContinuousLinearEquiv.toContinuousLinearMap
  have hpre : HasFDerivAt (fun x => (Q (x - a)).fst) A x := by
    simpa [A, Function.comp_def] using
      (A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a))
  have ht := ((hψ.differentiable (by simp)) (Q (x - a)).fst).hasFDerivAt.comp x hpre
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L q) ht.fderiv

theorem section4Reduced_volume_change {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val)) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (f : Section4FlatteningE n → ℝ) :
    (IntegrableOn f (section4FlatteningAnchorW a Q ε R h) ↔
      IntegrableOn (fun y => section4FlatteningAnchorDelta ε h (Q y).fst / (2 * ε) *
        f (section4FlatteningAnchorX ε h a Q y)) (section4FlatteningAnchorY Q ε R)) ∧
    (∫ x in section4FlatteningAnchorW a Q ε R h, f x) =
      ∫ y in section4FlatteningAnchorY Q ε R,
        section4FlatteningAnchorDelta ε h (Q y).fst / (2 * ε) *
          f (section4FlatteningAnchorX ε h a Q y) := by
  let X := section4FlatteningAnchorX ε h a Q
  let Y := section4FlatteningAnchorY Q ε R
  have hY : IsOpen Y := section4FlatteningY_isOpen Q
  have hbij := section4FlatteningAnchor_bijOn hn hε hR hc₁ hc₂ h hgeom a Q
  have hdiff := (section4FlatteningAnchor_map_contDiffOn hn hε hR hc₁ hc₂ h hgeom a Q).differentiableOn
    (by norm_num)
  have hder : ∀ y ∈ Y, HasFDerivWithinAt X (fderiv ℝ X y) Y y := by
    intro y hy
    exact ((hdiff y hy).differentiableAt (hY.mem_nhds hy)).hasFDerivAt.hasFDerivWithinAt
  have hdet (y : Section4FlatteningE n) (hy : y ∈ Y) :
      |(fderiv ℝ X y).det| = section4FlatteningAnchorDelta ε h (Q y).fst / (2 * ε) := by
    have hdt := section4FlatteningAnchor_map_det hn hε hR hc₁ hc₂ h hgeom a Q hy
    change (fderiv ℝ X y).det = _ at hdt
    rw [hdt]
    have ht : (Q y).fst ∈ Metric.ball 0 R := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hy.1
    have hgap := hgeom.2.1 (Q y).fst ht
    have hdpos : 0 < section4FlatteningAnchorDelta ε h (Q y).fst := by
      dsimp [section4FlatteningAnchorDelta]
      nlinarith [mul_nonneg hc₁.le (sq_nonneg ‖(Q y).fst‖)]
    exact abs_of_pos (div_pos hdpos (mul_pos (by norm_num) hε))
  have hEq : (fun y => |(fderiv ℝ X y).det| • f (X y)) =ᵐ[volume.restrict Y]
      (fun y => section4FlatteningAnchorDelta ε h (Q y).fst / (2 * ε) * f (X y)) := by
    filter_upwards [ae_restrict_mem hY.measurableSet] with y hy
    rw [hdet y hy, smul_eq_mul]
  constructor
  · rw [← hbij.image_eq]
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      hY.measurableSet hder hbij.injOn f).trans (integrable_congr hEq)
  · rw [← hbij.image_eq]
    exact (integral_image_eq_integral_abs_det_fderiv_smul volume
      hY.measurableSet hder hbij.injOn f).trans (integral_congr_ae hEq)

theorem section4Reduced_volume_pointwise {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val)) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    {ψ : Section4FlatteningE (n - 1) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (y q : Section4FlatteningE n) (hy : y ∈ section4FlatteningAnchorY Q ε R) :
    let D := ContinuousLinearMap.adjoint (fderiv ℝ (section4FlatteningAnchorX ε h a Q) y) q
    let c := (-2 * ε) • gradient (h 1).val (Q y).fst -
      ((Q y).snd + ε) • (gradient (h 0).val (Q y).fst - gradient (h 1).val (Q y).fst)
    section4FlatteningAnchorDelta ε h (Q y).fst / (2 * ε) *
      (fderiv ℝ (fun x => ψ (Q (x - a)).fst) (section4FlatteningAnchorX ε h a Q y)) q =
    (2 * ε)⁻¹ * (fderiv ℝ ψ (Q y).fst)
      (section4FlatteningAnchorDelta ε h (Q y).fst • (Q D).fst + (Q D).snd • c) := by
  dsimp only
  have hder : fderiv ℝ (section4FlatteningAnchorX ε h a Q) y =
      section4FlatteningMapDerivative ε (h 0).val (h 1).val Q y := by
    rw [← section4FlatteningMap_eq_anchorX]
    apply section4FlatteningMap_fderiv hε hc₁ (h 0).val (h 1).val
      (h 0).property (h 1).property
    · rw [section4FlatteningPair_eq_graphValues]
      exact hgeom
    · exact hy
  have hhor : (Q (section4FlatteningAnchorX ε h a Q y - a)).fst = (Q y).fst := by
    simp only [section4FlatteningAnchorX, add_sub_cancel_left,
      LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst]
  rw [section4Reduced_test_fderiv a Q hψ, hhor, hder]
  change _ = (2 * ε)⁻¹ * (fderiv ℝ ψ (Q y).fst)
    (section4FlatteningDelta ε (h 0).val (h 1).val (Q y).fst • _ + _)
  rw [section4Reduced_adjoint_flux hε]
  simp only [map_smul, smul_eq_mul, section4FlatteningAnchorDelta, section4FlatteningDelta]
  ring

theorem section4Reduced_transformed_volume {n : ℕ} {ε R c₁ c₂ : ℝ}
    (hn : 2 ≤ n) (hε : 0 < ε) (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : Fin 2 → PaperFormalization.Section4.section4C2Graph (n - 1) R)
    (hgeom : PaperFormalization.Section3.section3_graph_geometry R c₁ c₂
      (fun i => (h i).val)) (a : Section4FlatteningE n)
    (Q : Section4FlatteningE n ≃ₗᵢ[ℝ]
      WithLp 2 (Section4FlatteningE (n - 1) × ℝ))
    (q : Section4FlatteningE n → Section4FlatteningE n)
    (ψ : Section4FlatteningE (n - 1) → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hInt : IntegrableOn (fun x =>
      (fderiv ℝ (fun x => ψ (Q (x - a)).fst) x) (q x))
      (section4FlatteningAnchorW a Q ε R h)) :
    let X := section4FlatteningAnchorX ε h a Q
    let DV := fun y => ContinuousLinearMap.adjoint (fderiv ℝ X y) (q (X y))
    let H := fun y => (2 * ε)⁻¹ * (fderiv ℝ ψ (Q y).fst)
      (section4FlatteningAnchorDelta ε h (Q y).fst • (Q (DV y)).fst + (Q (DV y)).snd •
        ((-2 * ε) • gradient (h 1).val (Q y).fst - ((Q y).snd + ε) •
          (gradient (h 0).val (Q y).fst - gradient (h 1).val (Q y).fst)))
    IntegrableOn H (section4FlatteningAnchorY Q ε R) ∧
    (∫ x in section4FlatteningAnchorW a Q ε R h,
      (fderiv ℝ (fun x => ψ (Q (x - a)).fst) x) (q x)) =
      ∫ y in section4FlatteningAnchorY Q ε R, H y := by
  dsimp only
  let X := section4FlatteningAnchorX ε h a Q
  let Y := section4FlatteningAnchorY Q ε R
  let f := fun x => (fderiv ℝ (fun x => ψ (Q (x - a)).fst) x) (q x)
  have hchange := section4Reduced_volume_change hn hε hR hc₁ hc₂ h hgeom a Q f
  have hEq : (fun y => section4FlatteningAnchorDelta ε h (Q y).fst / (2 * ε) * f (X y))
      =ᵐ[volume.restrict Y]
      (fun y => (2 * ε)⁻¹ * (fderiv ℝ ψ (Q y).fst)
        (section4FlatteningAnchorDelta ε h (Q y).fst •
          (Q (ContinuousLinearMap.adjoint (fderiv ℝ X y) (q (X y)))).fst +
          (Q (ContinuousLinearMap.adjoint (fderiv ℝ X y) (q (X y)))).snd •
            ((-2 * ε) • gradient (h 1).val (Q y).fst - ((Q y).snd + ε) •
              (gradient (h 0).val (Q y).fst - gradient (h 1).val (Q y).fst)))) := by
    filter_upwards [ae_restrict_mem (section4FlatteningY_isOpen Q).measurableSet] with y hy
    exact section4Reduced_volume_pointwise hε hc₁ h hgeom a Q hψ y (q (X y)) hy
  exact ⟨(hchange.1.mp hInt).congr hEq, hchange.2.trans (integral_congr_ae hEq)⟩

end PaperFormalization.Internal

end
