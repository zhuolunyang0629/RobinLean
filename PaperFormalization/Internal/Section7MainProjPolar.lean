module

public import PaperFormalization.Frozen.Section5SphereProbability
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average
public import PaperFormalization.Internal.Section5SphereMass
public import PaperFormalization.Internal.Section5SphereCone
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Polar coordinates for integrable functions supported in a ball

`∫ f = |S| ∫₀^R r^{d−1} ∫ f(rθ) dP(θ) dr` for an integrable `f` vanishing off `ball 0 R`, with `P` the
normalized sphere measure `section5SphereProbability d hd 1`. Same argument as
`section5_compact_signed_polar` (which needs continuity); here only integrability is used. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology Pointwise
open PaperFormalization.Section5
namespace PaperFormalization.Internal

theorem section7_proj_integrable_polar
    (d : ℕ) (hd : 1 ≤ d) (R : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hfint : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfs : ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ → f x = 0) :
    (∫ x, f x ∂volume) =
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere).real Set.univ *
        ∫ r in Set.Ioo (0 : ℝ) R,
          r ^ (d - 1) * ∫ θ, f (r • θ) ∂(section5SphereProbability d hd 1 zero_lt_one) := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := Metric.sphere (0 : E) 1
  let μ : Measure S := (volume : Measure E).toSphere
  let ν := section5SphereProbability d hd 1 zero_lt_one
  let νs : Measure S := (μ Set.univ)⁻¹ • μ
  let P := Measure.volumeIoiPow (d - 1)
  let H := homeomorphUnitSphereProd E
  let F : S × Set.Ioi (0 : ℝ) → ℝ := fun p => f (H.symm p).val
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hμne : μ Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero volume)
  have hμtop : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  have hμscale : (μ Set.univ) • νs = μ := by
    change (μ Set.univ) • ((μ Set.univ)⁻¹ • μ) = μ
    rw [smul_smul]
    rw [ENNReal.mul_inv_cancel hμne hμtop, one_smul]
  have hmap : Measure.map (Subtype.val : S → E) νs = ν := by
    simpa only [νs, μ, ν] using section5_sphere_cone_identification d hd
  have hmean (r : ℝ) :
      (∫ θ, f (r • θ) ∂ν) = ∫ θ : S, f (r • (θ : E)) ∂νs := by
    calc
      (∫ θ : E, f (r • θ) ∂ν) =
          ∫ θ : E, f (r • θ) ∂Measure.map (Subtype.val : S → E) νs := by rw [hmap]
      _ = ∫ θ : S, f (r • (θ : E)) ∂νs := by
        exact (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map _
  have hangle (r : ℝ) :
      (∫ θ : S, f (r • (θ : E)) ∂μ) =
        ((μ Set.univ).toReal) * ∫ θ, f (r • θ) ∂ν := by
    calc
      (∫ θ : S, f (r • (θ : E)) ∂μ) =
          ∫ θ : S, f (r • (θ : E)) ∂((μ Set.univ) • νs) := by rw [hμscale]
      _ = (μ Set.univ).toReal * ∫ θ : S, f (r • (θ : E)) ∂νs := by
        rw [integral_smul_measure, smul_eq_mul]
      _ = (μ Set.univ).toReal * ∫ θ, f (r • θ) ∂ν := by
        rw [← hmean r]
  let Ω : Set E := ({0}ᶜ)
  have hsub : Integrable (fun x : Ω => f (x : E)) ((volume : Measure E).comap Subtype.val) := by
    exact (integrableOn_iff_comap_subtypeVal
      (measurableSet_singleton (0 : E)).compl).mp
        (hfint.integrableOn.mono_set (Set.subset_univ _))
  have hcompfun (x : Ω) : F (H x) = f (x : E) := by
    change f ((H.symm (H x) : Ω) : E) = f (x : E)
    rw [H.symm_apply_apply]
  have hprod : Integrable F (μ.prod P) := by
    have hc : Integrable (F ∘ H) ((volume : Measure E).comap Subtype.val) := by
      have heq : F ∘ H = fun x : Ω => f (x : E) := funext hcompfun
      simpa only [heq] using hsub
    simpa only [E, Ω, μ, P, finrank_euclideanSpace, Fintype.card_fin] using
      (volume.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
        (Homeomorph.measurableEmbedding H) (g := F)).mp hc
  have hpolar :
      (∫ x, f x ∂(volume : Measure E)) = ∫ p, F p ∂μ.prod P := by
    calc
      (∫ x, f x ∂(volume : Measure E)) =
          ∫ x : Ω, f (x : E) ∂((volume : Measure E).comap Subtype.val) := by
        rw [integral_subtype_comap (measurableSet_singleton (0 : E)).compl f,
          restrict_compl_singleton]
      _ = ∫ x : Ω, F (H x) ∂((volume : Measure E).comap Subtype.val) := by
        apply integral_congr_ae
        filter_upwards with x
        exact (hcompfun x).symm
      _ = ∫ p, F p ∂μ.prod P := by
        simpa only [E, Ω, μ, P, finrank_euclideanSpace, Fintype.card_fin] using
          volume.measurePreserving_homeomorphUnitSphereProd.integral_comp
            (Homeomorph.measurableEmbedding H) F
  have hpolarFubini :
      (∫ p, F p ∂μ.prod P) =
        ∫ r : Set.Ioi (0 : ℝ), ∫ θ : S, f ((r : ℝ) • (θ : E)) ∂μ ∂P := by
    rw [integral_prod_symm F hprod]
    apply integral_congr_ae
    filter_upwards with r
    apply integral_congr_ae
    filter_upwards with θ
    simp [F, H, homeomorphUnitSphereProd_symm_apply_coe]
  let G : ℝ → ℝ := fun r => ∫ θ, f (r • θ) ∂ν
  have hradial :
      (∫ r : Set.Ioi (0 : ℝ), G r ∂P) =
        ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * G r ∂volume := by
    calc
      (∫ r : Set.Ioi (0 : ℝ), G r ∂P) =
          ∫ r : Set.Ioi (0 : ℝ),
            Real.toNNReal ((r : ℝ) ^ (d - 1)) • G r ∂((volume : Measure ℝ).comap Subtype.val) := by
        simp only [P, Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul]
        exact (measurable_subtype_coe.pow_const _).real_toNNReal
      _ = ∫ r in Set.Ioi (0 : ℝ),
            Real.toNNReal (r ^ (d - 1)) • G r ∂volume :=
        integral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => Real.toNNReal (r ^ (d - 1)) • G r)
      _ = ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * G r ∂volume := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        change ((Real.toNNReal (r ^ (d - 1)) : ℝ) * G r) =
          r ^ (d - 1) * G r
        rw [Real.coe_toNNReal _ (pow_nonneg hr.le _)]
  have hnorm : ∀ᵐ θ ∂ν, ‖θ‖ = 1 := by
    change ∀ᵐ θ ∂((Measure.euclideanHausdorffMeasure (d - 1)
      (Metric.sphere (0 : E) 1))⁻¹ •
        (Measure.euclideanHausdorffMeasure (d - 1)).restrict
          (Metric.sphere (0 : E) 1)), ‖θ‖ = 1
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with θ hθ
    exact mem_sphere_zero_iff_norm.mp hθ
  have htail (r : ℝ) (hr : 0 < r) (hRr : ¬ r < R) : G r = 0 := by
    have hz (θ : E) (hθ : ‖θ‖ = 1) : f (r • θ) = 0 := by
      apply hfs
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one]
      exact not_lt.mp hRr
    calc
      G r = ∫ θ, (0 : ℝ) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hnorm] with θ hθ
        exact hz θ hθ
      _ = 0 := by simp
  have htruncate :
      (∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * G r ∂volume) =
        ∫ r in Set.Ioo (0 : ℝ) R, r ^ (d - 1) * G r ∂volume := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : 0 < r
    · by_cases hRr : r < R
      · simp [hr, hRr]
      · simp [hr, hRr, htail r hr hRr]
    · simp [hr]
  calc
    (∫ x, f x ∂volume) = ∫ p, F p ∂μ.prod P := hpolar
    _ = ∫ r : Set.Ioi (0 : ℝ), ∫ θ : S, f ((r : ℝ) • (θ : E)) ∂μ ∂P := hpolarFubini
    _ = ((volume : Measure E).toSphere).real Set.univ *
        ∫ r : Set.Ioi (0 : ℝ), G r ∂P := by
      calc
        _ = ∫ r : Set.Ioi (0 : ℝ), ((μ Set.univ).toReal) * G r ∂P := by
          apply integral_congr_ae
          filter_upwards with r
          simpa [G] using hangle (r : ℝ)
        _ = ((volume : Measure E).toSphere).real Set.univ *
              ∫ r : Set.Ioi (0 : ℝ), G r ∂P := by
          rw [integral_const_mul]
          rfl
    _ = ((volume : Measure E).toSphere).real Set.univ *
        ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * G r ∂volume := by
      rw [hradial]
    _ = _ := by
      rw [htruncate]

/-- The sphere normalisation `|S|` is positive. -/
theorem section7_proj_sphere_real_pos (d : ℕ) (hd : 1 ≤ d) :
    0 < ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere).real Set.univ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  change 0 < ENNReal.toReal (((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) Set.univ)
  exact ENNReal.toReal_pos
    (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero volume))
    (measure_ne_top _ _)

/-- Almost every point of the normalized sphere measure has norm `1`. -/
theorem section7_proj_sphere_ae_norm (d : ℕ) (hd : 1 ≤ d) :
    ∀ᵐ θ ∂(section5SphereProbability d hd 1 zero_lt_one), ‖θ‖ = 1 := by
  change ∀ᵐ θ ∂((Measure.euclideanHausdorffMeasure (d - 1)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ •
      (Measure.euclideanHausdorffMeasure (d - 1)).restrict
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)), ‖θ‖ = 1
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with θ hθ
  exact mem_sphere_zero_iff_norm.mp hθ

end PaperFormalization.Internal

end
