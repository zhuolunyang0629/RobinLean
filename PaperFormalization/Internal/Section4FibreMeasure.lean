module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Product coordinates and measure transport for Section 4 fibres

The orthonormal coordinate chart identifies Euclidean volume with the product
of tangential and vertical volume. Restrictions to the cylinder inherit this
identification, including set integrals and the usual function spaces.
-/

set_option autoImplicit false
@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PaperFormalization.Internal

abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Euclidean coordinates in the orthonormal product chart. -/
noncomputable def fibreCoordinateEquiv {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) : E n ≃ᵐ E (n - 1) × ℝ :=
  Q.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (E (n - 1) × ℝ)).symm

theorem fibreCoordinateEquiv_apply {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (y : E n) :
    fibreCoordinateEquiv Q y = ((Q y).fst, (Q y).snd) := rfl

theorem fibreCoordinateEquiv_measurePreserving {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) :
    MeasurePreserving (fibreCoordinateEquiv Q) (volume : Measure (E n))
      ((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)) := by
  change MeasurePreserving
    ((MeasurableEquiv.toLp 2 (E (n - 1) × ℝ)).symm ∘ Q) _ _
  have hW : MeasurePreserving (@WithLp.ofLp 2 (E (n - 1) × ℝ))
      (volume : Measure (WithLp 2 (E (n - 1) × ℝ)))
      ((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)) :=
    WithLp.volume_preserving_ofLp (E (n - 1)) ℝ
  exact MeasurePreserving.comp hW (LinearIsometryEquiv.measurePreserving Q)

theorem fibreCylinder_preimage {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ)) (R ε : ℝ) :
    (fibreCoordinateEquiv Q) ⁻¹'
      (Metric.ball (0 : E (n - 1)) R ×ˢ Set.Ioo (-ε) ε) =
    {y : E n | ‖(Q y).fst‖ < R ∧ |(Q y).snd| < ε} := by
  ext y
  simp [fibreCoordinateEquiv, Metric.mem_ball, Set.mem_Ioo, abs_lt]

theorem fibreCoordinateEquiv_restrict_measurePreserving {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {s : Set (E (n - 1) × ℝ)} (hs : MeasurableSet s) :
    MeasurePreserving (fibreCoordinateEquiv Q)
      (volume.restrict ((fibreCoordinateEquiv Q) ⁻¹' s))
      (((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)).restrict s) :=
  (fibreCoordinateEquiv_measurePreserving Q).restrict_preimage hs

theorem integral_fibreCoordinateEquiv {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {s : Set (E (n - 1) × ℝ)} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [CompleteSpace F]
    (f : E (n - 1) × ℝ → F) :
    (∫ y in (fibreCoordinateEquiv Q) ⁻¹' s,
      f (fibreCoordinateEquiv Q y) ∂(volume : Measure (E n))) =
      ∫ p in s, f p ∂((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)) :=
  (fibreCoordinateEquiv_measurePreserving Q).setIntegral_preimage_emb
    (fibreCoordinateEquiv Q).measurableEmbedding f s

theorem integrableOn_fibreCoordinateEquiv_iff {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {s : Set (E (n - 1) × ℝ)} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [CompleteSpace F]
    (f : E (n - 1) × ℝ → F) :
    IntegrableOn f s ((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)) ↔
      IntegrableOn (f ∘ fibreCoordinateEquiv Q) ((fibreCoordinateEquiv Q) ⁻¹' s)
        (volume : Measure (E n)) := by
  exact ((fibreCoordinateEquiv_measurePreserving Q).integrableOn_comp_preimage
    (fibreCoordinateEquiv Q).measurableEmbedding).symm

theorem memLp_fibreCoordinateEquiv_iff {n : ℕ}
    (Q : E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ))
    {s : Set (E (n - 1) × ℝ)} (hs : MeasurableSet s) {p : ℝ≥0∞}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [CompleteSpace F]
    (f : E (n - 1) × ℝ → F) :
    MemLp f p (((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)).restrict s) ↔
      MemLp (f ∘ fibreCoordinateEquiv Q) p
        (volume.restrict ((fibreCoordinateEquiv Q) ⁻¹' s)) := by
  let e := fibreCoordinateEquiv Q
  constructor
  · intro hf
    exact hf.comp_measurePreserving
      (fibreCoordinateEquiv_restrict_measurePreserving Q hs)
  · intro hf
    have hsym := MeasurePreserving.symm e (fibreCoordinateEquiv_measurePreserving Q)
    have hpre : e.symm ⁻¹' (e ⁻¹' s) = s := by
      ext x
      simp
    have hrev := (hsym.restrict_preimage (hs.preimage e.measurable))
    rw [hpre] at hrev
    have h := hf.comp_measurePreserving hrev
    have hfun : (f ∘ e) ∘ e.symm = f := by
      funext x
      exact congrArg f (e.apply_symm_apply x)
    rw [hfun] at h
    exact h


end PaperFormalization.Internal
