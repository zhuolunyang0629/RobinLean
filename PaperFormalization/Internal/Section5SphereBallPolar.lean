module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option autoImplicit false

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped NNReal ENNReal Pointwise

namespace PaperFormalization.Internal

/-- Tonelli form of polar integration, with the radial integral on the outside. -/
theorem section5_lintegral_polar (d : ℕ) (hd : 1 ≤ d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂volume) =
      ∫⁻ r : Ioi (0 : ℝ), ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        f ((r : ℝ) • (θ : EuclideanSpace ℝ (Fin d)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
        ∂Measure.volumeIoiPow (d - 1) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let H := homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))
  let F : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun p => f (H.symm p).val
  have hF : Measurable F := hf.comp (measurable_subtype_coe.comp H.symm.measurable)
  have hp := (volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_homeomorphUnitSphereProd
  calc
    (∫⁻ x, f x ∂volume) = ∫⁻ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        f x ∂(volume.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton 0).compl,
        restrict_compl_singleton]
    _ = ∫⁻ p, F p ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod
        (Measure.volumeIoiPow (d - 1))) := by
      simpa only [F, H, Homeomorph.symm_apply_apply, finrank_euclideanSpace,
        Fintype.card_fin] using hp.lintegral_comp_emb H.measurableEmbedding F
    _ = _ := by
      simpa only [F, H, homeomorphUnitSphereProd_symm_apply_coe] using
        lintegral_prod_symm (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere)
          (ν := Measure.volumeIoiPow (d - 1)) F hF.aemeasurable

end PaperFormalization.Internal

namespace PaperFormalization.Internal

/-- Polar integration restricted to an open ball. -/
theorem section5_lintegral_ball_polar (d : ℕ) (hd : 1 ≤ d) (R : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in ball 0 R, f x ∂volume) =
      ∫⁻ r : Ioi (0 : ℝ),
        (if (r : ℝ) < R then
          ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            f ((r : ℝ) • (θ : EuclideanSpace ℝ (Fin d)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
        else 0) ∂Measure.volumeIoiPow (d - 1) := by
  rw [← lintegral_indicator isOpen_ball.measurableSet f,
    section5_lintegral_polar d hd _ (hf.indicator isOpen_ball.measurableSet)]
  apply lintegral_congr
  intro r
  have hmem (θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      (r : ℝ) • (θ : EuclideanSpace ℝ (Fin d)) ∈ ball 0 R ↔ (r : ℝ) < R := by
    simp only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos r.property.out,
      mem_sphere_zero_iff_norm.mp θ.property, mul_one]
  split_ifs with hr
  · apply lintegral_congr
    intro θ
    exact indicator_of_mem (hmem θ |>.mpr hr) f
  · have hz : (fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
        (ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator f
          ((r : ℝ) • (θ : EuclideanSpace ℝ (Fin d)))) = fun _ => 0 := by
      funext θ
      exact indicator_of_notMem (fun h => hr ((hmem θ).mp h)) f
    rw [hz, lintegral_zero]

/-- A uniform bound on every angular integral integrates to the ball bound. -/
theorem section5_lintegral_ball_le (d : ℕ) (hd : 1 ≤ d) (R : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hf : Measurable f)
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hs : ∀ (r : ℝ), 0 < r → r < R →
      (∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        f (r • (θ : EuclideanSpace ℝ (Fin d)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) ≤
          C * (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ) :
    (∫⁻ x in ball 0 R, f x ∂volume) ≤
      C * volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
  have hmass := section5_lintegral_ball_polar d hd R (fun _ => 1) measurable_const
  simp only [lintegral_one, Measure.restrict_apply_univ] at hmass
  rw [section5_lintegral_ball_polar d hd R f hf, hmass,
    ← lintegral_const_mul' C _ hC]
  apply lintegral_mono
  intro r
  dsimp only
  split_ifs with hr
  · exact hs r r.property.out hr
  · simp

end PaperFormalization.Internal

end
