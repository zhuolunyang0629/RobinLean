module

public import PaperFormalization.Internal.GraphArea
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Surface measure and integral transfer for C¹ scalar graphs

The graph area formula identifies restricted Euclidean Hausdorff measure with
weighted tangential volume pushed forward by the graph parametrization. A
measurable embedding on the open parameter domain then transfers nonnegative
and real integrals. The real identity uses the usual Bochner convention and
is stated for every integrand.
-/

set_option autoImplicit false

public section

open MeasureTheory MeasureTheory.Measure Set Filter Metric TopologicalSpace
open scoped NNReal ENNReal Topology ContDiff Function
namespace PaperFormalization.Internal
-- Measurability is global, even when the function is only C¹ on U.
theorem measurable_graphAreaJacobian {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (graphAreaJacobian φ) := by
  exact (measurable_const.add ((measurable_fderiv ℝ φ).norm.pow_const 2)).sqrt

theorem graphAreaParam_continuousOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : F) (Q : F ≃ₗᵢ[ℝ] WithLp 2 (E × ℝ)) (c : ℝ)
    {φ : E → ℝ} {U : Set E} (hφ : ContinuousOn φ U) :
    ContinuousOn (graphAreaParam a Q c φ) U := by
  exact continuousOn_const.add (Q.symm.continuous.comp_continuousOn
    ((WithLp.prod_continuous_toLp 2 _ _).comp_continuousOn
      (continuousOn_id.prodMk (continuousOn_const.add hφ))))

theorem map_withDensity_graphAreaJacobian
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {d : ℕ} (a : F)
    (Q : F ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (c : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) :
    Measure.map (graphAreaParam a Q c φ)
        ((volume.restrict U).withDensity (fun t => ENNReal.ofReal (graphAreaJacobian φ t))) =
      (euclideanHausdorffMeasure d : Measure F).restrict (graphAreaParam a Q c φ '' U) := by
  let Φ := graphAreaParam a Q c φ
  let J := fun t => ENNReal.ofReal (graphAreaJacobian φ t)
  have hΦ := graphAreaParam_continuousOn a Q c hφ.continuousOn
  have hΦm : AEMeasurable Φ (volume.restrict U) := hΦ.aemeasurable hU.measurableSet
  have hΦw : AEMeasurable Φ ((volume.restrict U).withDensity J) :=
    hΦm.mono_ac (withDensity_absolutelyContinuous _ _)
  have hΦemb := hΦ.measurableEmbedding hU.measurableSet
    (graphAreaParam_injective a Q c φ).injOn
  apply Measure.ext
  intro B hB
  have hpre : MeasurableSet (Φ ⁻¹' B ∩ U) := by
    have hs := (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.mpr
      (hΦemb.measurable hB)
    convert hs using 1
    ext t
    simp [Φ, Set.domRestrict, and_comm]
  have hpre₀ : NullMeasurableSet (Φ ⁻¹' B) (volume.restrict U) :=
    hΦm.nullMeasurableSet_preimage hB
  rw [Measure.map_apply_of_aemeasurable hΦw hB, withDensity_apply₀ _ hpre₀,
    Measure.restrict_apply hB, restrict_restrict₀ hpre₀,
    ← euclideanHausdorffMeasure_graphAreaParam_image a Q c hU hφ hpre
      Set.inter_subset_right, Set.image_preimage_inter]

theorem restrict_map_withDensity_graphAreaJacobian
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {d : ℕ} (a : F)
    (Q : F ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (c : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) :
    Measure.map (U.domRestrict (graphAreaParam a Q c φ))
        (Measure.comap ((↑) : U → EuclideanSpace ℝ (Fin d))
          (volume.withDensity (fun t => ENNReal.ofReal (graphAreaJacobian φ t)))) =
      (euclideanHausdorffMeasure d : Measure F).restrict (graphAreaParam a Q c φ '' U) := by
  classical
  let Φ := graphAreaParam a Q c φ
  let J := fun t => ENNReal.ofReal (graphAreaJacobian φ t)
  let Ψ := U.piecewise Φ 0
  have hΨ : Measurable Ψ :=
    ContinuousOn.measurable_piecewise (graphAreaParam_continuousOn a Q c hφ.continuousOn)
      continuous_zero.continuousOn hU.measurableSet
  have heq : Set.EqOn Ψ Φ U := Set.piecewise_eqOn _ _ _
  have hsubeq : Ψ ∘ ((↑) : U → EuclideanSpace ℝ (Fin d)) = U.domRestrict Φ := by
    funext t
    exact heq t.2
  rw [← hsubeq, ← Measure.map_map hΨ measurable_subtype_coe,
    map_comap_subtype_coe hU.measurableSet, restrict_withDensity hU.measurableSet]
  have hae : Ψ =ᵐ[(volume.restrict U).withDensity J] Φ := by
    apply Measure.AbsolutelyContinuous.ae_eq (withDensity_absolutelyContinuous _ _)
    filter_upwards [ae_restrict_mem hU.measurableSet] with t ht
    exact heq ht
  rw [Measure.map_congr hae]
  exact map_withDensity_graphAreaJacobian a Q c hU hφ

theorem lintegral_graphAreaParam_image
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {d : ℕ} (a : F)
    (Q : F ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (c : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) (f : F → ℝ≥0∞) :
    (∫⁻ x in graphAreaParam a Q c φ '' U, f x ∂euclideanHausdorffMeasure d) =
      ∫⁻ t in U, ENNReal.ofReal (graphAreaJacobian φ t) * f (graphAreaParam a Q c φ t) := by
  rw [← restrict_map_withDensity_graphAreaJacobian a Q c hU hφ,
    ((graphAreaParam_continuousOn a Q c hφ.continuousOn).measurableEmbedding hU.measurableSet
      (graphAreaParam_injective a Q c φ).injOn).lintegral_map]
  simp only [Set.domRestrict_apply, ← Function.comp_apply (f := f)]
  rw [← (MeasurableEmbedding.subtype_coe hU.measurableSet).lintegral_map,
    map_comap_subtype_coe hU.measurableSet,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _ _ _ hU.measurableSet]
  · rfl
  · simp only [eventually_true, ENNReal.ofReal_lt_top]
  · exact (measurable_graphAreaJacobian φ).ennreal_ofReal.aemeasurable

theorem integral_graphAreaParam_image
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {d : ℕ} (a : F)
    (Q : F ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (c : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) (f : F → ℝ) :
    (∫ x in graphAreaParam a Q c φ '' U, f x ∂euclideanHausdorffMeasure d) =
      ∫ t in U, f (graphAreaParam a Q c φ t) * graphAreaJacobian φ t := by
  rw [← restrict_map_withDensity_graphAreaJacobian a Q c hU hφ,
    ((graphAreaParam_continuousOn a Q c hφ.continuousOn).measurableEmbedding hU.measurableSet
      (graphAreaParam_injective a Q c φ).injOn).integral_map]
  simp only [Set.domRestrict_apply, ← Function.comp_apply (f := f), ENNReal.ofReal]
  rw [← (MeasurableEmbedding.subtype_coe hU.measurableSet).integral_map,
    map_comap_subtype_coe hU.measurableSet,
    setIntegral_withDensity_eq_setIntegral_smul₀
      (measurable_graphAreaJacobian φ).real_toNNReal.aemeasurable _ hU.measurableSet]
  congr with t
  rw [NNReal.smul_def, Real.coe_toNNReal _ (zero_le_one.trans (one_le_graphAreaJacobian φ t)),
    smul_eq_mul, mul_comm]

end PaperFormalization.Internal
