module

public import PaperFormalization.Frozen.Section5SphereProbability
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average
import PaperFormalization.Internal.Section5SphereMass
import PaperFormalization.Internal.Section5SphereCone
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology Pointwise
open PaperFormalization.Section5
namespace PaperFormalization.Internal

theorem section5_compact_signed_polar
    (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Metric.ball 0 R) :
    (∫ x, f x ∂volume) =
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere).real Set.univ *
        ∫ r in Set.Ioo (0 : ℝ) R,
          r ^ (d - 1) * average (section5SphereProbability d hd 1 zero_lt_one)
            (fun θ => f (r • θ)) := by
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
  have hνsprob : IsProbabilityMeasure νs := by
    constructor
    change (μ Set.univ)⁻¹ * μ Set.univ = 1
    exact ENNReal.inv_mul_cancel hμne hμtop
  letI := hνsprob
  have hνprob : IsProbabilityMeasure ν := by
    constructor
    exact (section5_sphere_mass d hd 1 zero_lt_one).2.2
  letI := hνprob
  have hμscale : (μ Set.univ) • νs = μ := by
    change (μ Set.univ) • ((μ Set.univ)⁻¹ • μ) = μ
    rw [smul_smul]
    rw [ENNReal.mul_inv_cancel hμne hμtop, one_smul]
  have hmap : Measure.map (Subtype.val : S → E) νs = ν := by
    simpa only [νs, μ, ν] using section5_sphere_cone_identification d hd
  have hmean (r : ℝ) :
      average ν (fun θ : E => f (r • θ)) =
        ∫ θ : S, f (r • (θ : E)) ∂νs := by
    rw [average_eq_integral]
    calc
      (∫ θ : E, f (r • θ) ∂ν) =
          ∫ θ : E, f (r • θ) ∂Measure.map (Subtype.val : S → E) νs := by rw [hmap]
      _ = ∫ θ : S, f (r • (θ : E)) ∂νs := by
        exact (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map _
  have hangle (r : ℝ) :
      (∫ θ : S, f (r • (θ : E)) ∂μ) =
        ((μ Set.univ).toReal) * average ν (fun θ : E => f (r • θ)) := by
    calc
      (∫ θ : S, f (r • (θ : E)) ∂μ) =
          ∫ θ : S, f (r • (θ : E)) ∂((μ Set.univ) • νs) := by rw [hμscale]
      _ = (μ Set.univ).toReal * ∫ θ : S, f (r • (θ : E)) ∂νs := by
        rw [integral_smul_measure, smul_eq_mul]
      _ = (μ Set.univ).toReal * average ν (fun θ : E => f (r • θ)) := by
        rw [← hmean r]
  have hfint : Integrable f (volume : Measure E) := hf.integrable_of_hasCompactSupport hfc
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
  let G : ℝ → ℝ := fun r => average ν (fun θ : E => f (r • θ))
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
  have htail (r : ℝ) (hr : 0 < r) (hRr : ¬ r < R) :
      average ν (fun θ : E => f (r • θ)) = 0 := by
    have hz (θ : E) (hθ : ‖θ‖ = 1) : f (r • θ) = 0 := by
      by_contra hne
      have ht : r • θ ∈ tsupport f := by
        change r • θ ∈ closure (Function.support f)
        exact subset_closure (by simpa [Function.mem_support] using hne)
      have hball : r • θ ∈ Metric.ball (0 : E) R := hfs ht
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one] at hball
      exact hRr hball
    rw [average_eq_integral]
    calc
      (∫ θ, f (r • θ) ∂ν) = ∫ θ, (0 : ℝ) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hnorm] with θ hθ
        exact hz θ hθ
      _ = 0 := by simpa using (integral_zero : ∫ θ : E, (0 : ℝ) ∂ν)
  have htruncate :
      (∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * average ν (fun θ : E => f (r • θ)) ∂volume) =
        ∫ r in Set.Ioo (0 : ℝ) R,
          r ^ (d - 1) * average ν (fun θ : E => f (r • θ)) ∂volume := by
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
        _ = ∫ r : Set.Ioi (0 : ℝ),
              ((μ Set.univ).toReal) * G r ∂P := by
          apply integral_congr_ae
          filter_upwards with r
          simpa [G] using hangle (r : ℝ)
        _ = ((volume : Measure E).toSphere).real Set.univ *
              ∫ r : Set.Ioi (0 : ℝ), G r ∂P := by
          rw [integral_const_mul]
          change ((volume : Measure E).toSphere Set.univ).toReal *
              (∫ r : Set.Ioi (0 : ℝ), G r ∂P) =
            ((volume : Measure E).toSphere).real Set.univ *
              (∫ r : Set.Ioi (0 : ℝ), G r ∂P)
          rfl
    _ = ((volume : Measure E).toSphere).real Set.univ *
        ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * G r ∂volume := by
      rw [hradial]
    _ = ((volume : Measure E).toSphere).real Set.univ *
        ∫ r in Set.Ioo (0 : ℝ) R,
          r ^ (d - 1) * average ν (fun θ : E => f (r • θ)) ∂volume := by
      rw [htruncate]


end PaperFormalization.Internal
