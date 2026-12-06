module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Volume transport for graph strips in orthonormal coordinates

Measurable vertical shears preserve product volume. On a measurable parameter
set, a locally continuous graph height agrees with its measurable extension
by zero. Restricting the shear and composing with the orthonormal chart gives
the exact physical strip volume and set-integral identities.
-/

set_option autoImplicit false

public section

open MeasureTheory MeasureTheory.Measure

namespace PaperFormalization.Internal

/-- A measurable graph shear followed by an orthonormal coordinate change and
translation preserves volume and is a measurable embedding. -/
theorem measurePreserving_orthonormal_graph_shear
    {d n : ℕ}
    (x : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) :
    let Ψ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ x + Q.symm (WithLp.toLp 2 (p.1, φ p.1 + p.2))
    MeasurePreserving Ψ
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ))
        (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧
      MeasurableEmbedding Ψ := by
  let e : (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ
      (EuclideanSpace ℝ (Fin d) × ℝ) :=
    { toFun := fun p ↦ (p.1, φ p.1 + p.2)
      invFun := fun p ↦ (p.1, -φ p.1 + p.2)
      left_inv := fun p ↦ Prod.ext rfl (neg_add_cancel_left _ _)
      right_inv := fun p ↦ Prod.ext rfl (add_neg_cancel_left _ _)
      measurable_toFun :=
        measurable_fst.prodMk ((hφ.comp measurable_fst).add measurable_snd)
      measurable_invFun :=
        measurable_fst.prodMk ((hφ.comp measurable_fst).neg.add measurable_snd) }
  have he_apply (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      e p = (p.1, φ p.1 + p.2) := rfl
  have he : MeasurePreserving e
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ)) :=
    (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin d)))).skew_product
      ((hφ.comp measurable_fst).add measurable_snd)
      (Filter.Eventually.of_forall fun y ↦
        (measurePreserving_add_left (volume : Measure ℝ) (φ y)).map_eq)
  constructor
  · simpa only [Function.comp_def, he_apply] using
      (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin n))) x).comp
        (Q.symm.measurePreserving.comp
          ((WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin d)) ℝ).comp he))
  · have htoLp : MeasurableEmbedding
        (@WithLp.toLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) :=
      (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)).measurableEmbedding
    have hQ : MeasurableEmbedding Q.symm := Q.symm.toMeasurableEquiv.measurableEmbedding
    simpa only [Function.comp_def, he_apply] using
      (measurableEmbedding_addLeft x).comp (hQ.comp (htoLp.comp e.measurableEmbedding))

/-- The literal graph-strip map pushes restricted parameter volume to physical
volume on its image, assuming continuity of the graph only on the parameter set. -/
theorem map_orthonormal_graph_strip_volume
    {d n : ℕ}
    (x : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) (hφ : ContinuousOn φ s) (a : ℝ) :
    let Ψ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ x + Q.symm (WithLp.toLp 2 (p.1, φ p.1 + p.2))
    let C := s ×ˢ Set.Icc (0 : ℝ) a
    Measure.map Ψ
        (((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
          (volume : Measure ℝ)).restrict C) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ψ '' C) := by
  classical
  let φ₀ : EuclideanSpace ℝ (Fin d) → ℝ := s.piecewise φ 0
  let Ψ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ x + Q.symm (WithLp.toLp 2 (p.1, φ p.1 + p.2))
  let Ψ₀ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ x + Q.symm (WithLp.toLp 2 (p.1, φ₀ p.1 + p.2))
  let C := s ×ˢ Set.Icc (0 : ℝ) a
  have hφ₀ : Measurable φ₀ :=
    hφ.measurable_piecewise continuous_zero.continuousOn hs
  obtain ⟨hpres, hemb⟩ := measurePreserving_orthonormal_graph_shear x Q hφ₀
  have hC : MeasurableSet C := hs.prod measurableSet_Icc
  have heq : Set.EqOn Ψ Ψ₀ C := by
    intro p hp
    dsimp only [Ψ, Ψ₀, φ₀]
    rw [Set.piecewise_eq_of_mem s φ 0 hp.1]
  change Measure.map Ψ
      (((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        (volume : Measure ℝ)).restrict C) =
    (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ψ '' C)
  rw [Measure.map_congr (heq.aeEq_restrict hC), Set.image_congr (fun p hp ↦ heq hp)]
  exact (hpres.restrict_image_emb hemb C).map_eq

/-- Integration over a physical graph strip agrees with integration after its
literal parametrization. This equality also covers nonintegrable integrands. -/
theorem integral_orthonormal_graph_strip_volume
    {d n : ℕ}
    (x : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) (hφ : ContinuousOn φ s) (a : ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) :
    let Ψ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin n) :=
      fun p ↦ x + Q.symm (WithLp.toLp 2 (p.1, φ p.1 + p.2))
    let C := s ×ˢ Set.Icc (0 : ℝ) a
    (∫ p in C, H (Ψ p)
      ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ))) =
      ∫ z in Ψ '' C, H z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  classical
  let φ₀ : EuclideanSpace ℝ (Fin d) → ℝ := s.piecewise φ 0
  let Ψ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ x + Q.symm (WithLp.toLp 2 (p.1, φ p.1 + p.2))
  let Ψ₀ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ x + Q.symm (WithLp.toLp 2 (p.1, φ₀ p.1 + p.2))
  let C := s ×ˢ Set.Icc (0 : ℝ) a
  have hφ₀ : Measurable φ₀ :=
    hφ.measurable_piecewise continuous_zero.continuousOn hs
  obtain ⟨hpres, hemb⟩ := measurePreserving_orthonormal_graph_shear x Q hφ₀
  have hC : MeasurableSet C := hs.prod measurableSet_Icc
  have heq : Set.EqOn Ψ Ψ₀ C := by
    intro p hp
    dsimp only [Ψ, Ψ₀, φ₀]
    rw [Set.piecewise_eq_of_mem s φ 0 hp.1]
  change (∫ p in C, H (Ψ p)
      ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ))) =
    ∫ z in Ψ '' C, H z ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))
  calc
    (∫ p in C, H (Ψ p)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ))) =
        ∫ p in C, H (Ψ₀ p)
          ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ)) :=
      setIntegral_congr_fun hC (fun p hp ↦ congrArg H (heq hp))
    _ = ∫ z in Ψ₀ '' C, H z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      (hpres.setIntegral_image_emb hemb H C).symm
    _ = ∫ z in Ψ '' C, H z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
      rw [Set.image_congr (fun p hp ↦ heq hp)]

end PaperFormalization.Internal

end
