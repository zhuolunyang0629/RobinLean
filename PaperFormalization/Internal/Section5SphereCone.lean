module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperFormalization.Internal.Section5SphereIsometry
public import PaperFormalization.Internal.Section5SphereMass

set_option autoImplicit false

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped NNReal ENNReal Pointwise

namespace PaperFormalization.Internal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

/-- Compactness of the orthogonal group in its operator topology. -/
theorem section5_compact_unitary_operators :
    IsCompact (unitary (V →L[ℝ] V) : Set (V →L[ℝ] V)) := by
  apply (isCompact_closedBall (0 : V →L[ℝ] V) 1).of_isClosed_subset isClosed_unitary
  intro u hu
  simpa only [mem_closedBall, dist_zero_right] using
    (CStarRing.norm_of_mem_unitary hu).le

variable [MeasurableSpace V] [BorelSpace V]

/-- Invariant probabilities supported on one sphere agree, by compact-group averaging. -/
theorem section5_sphere_invariant_probability_unique
    (μ ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ Q : V ≃ₗᵢ[ℝ] V, Measure.map Q μ = μ)
    (hν : ∀ Q : V ≃ₗᵢ[ℝ] V, Measure.map Q ν = ν)
    (hsμ : ∀ᵐ x ∂μ, ‖x‖ = 1) (hsν : ∀ᵐ x ∂ν, ‖x‖ = 1) : μ = ν := by
  let G : Type _ := ↥(unitary (V →L[ℝ] V))
  let : CompactSpace G := isCompact_iff_compactSpace.mp (section5_compact_unitary_operators (V := V))
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let m : Measure G := Measure.haarMeasure ⊤
  let : IsProbabilityMeasure m := ⟨by
    simpa only [TopologicalSpace.PositiveCompacts.coe_top] using (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G)))⟩
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  let F : V → ℝ≥0∞ := fun x => f x
  have hF : Measurable F := ENNReal.continuous_coe.measurable.comp f.continuous.measurable
  have hkernel : Measurable (fun p : G × V => F ((p.1⁻¹ : G).val p.2)) := by
    apply hF.comp
    have hi : Continuous (fun p : G × V => (p.1⁻¹ : G)) :=
      (continuous_fst : Continuous (Prod.fst : G × V → G)).inv
    have ho : Continuous (fun p : G × V => ((p.1⁻¹ : G).val : V →L[ℝ] V)) :=
      continuous_subtype_val.comp hi
    exact (ho.clm_apply continuous_snd).measurable
  have hconst (x y : V) (hxy : ‖x‖ = ‖y‖) :
      (∫⁻ g : G, F ((g⁻¹ : G).val x) ∂m) =
        ∫⁻ g : G, F ((g⁻¹ : G).val y) ∂m := by
    let Q : V ≃ₗᵢ[ℝ] V := (ℝ ∙ (x - y))ᗮ.reflection
    have hQ : Q x = y := Submodule.reflection_sub hxy
    let q : G := Unitary.linearIsometryEquiv.symm Q
    have hq : (q : V →L[ℝ] V) x = y := hQ
    have hqi : (q⁻¹ : G).val y = x := by
      rw [← hq]
      change ((q⁻¹ * q : G).val) x = x
      simp
    have hact (g : G) : ((q * g)⁻¹ : G).val y = (g⁻¹ : G).val x := by
      rw [mul_inv_rev]
      change (g⁻¹ : G).val ((q⁻¹ : G).val y) = _
      rw [hqi]
    calc
      _ = ∫⁻ g : G, F (((q * g)⁻¹ : G).val y) ∂m := by simp only [hact]
      _ = _ := lintegral_mul_left_eq_self (μ := m) (fun g : G => F ((g⁻¹ : G).val y)) q
  have havg (ρ : Measure V) [IsProbabilityMeasure ρ]
      (hinv : ∀ Q : V ≃ₗᵢ[ℝ] V, Measure.map Q ρ = ρ) :
      (∫⁻ x, F x ∂ρ) = ∫⁻ x, ∫⁻ g : G, F ((g⁻¹ : G).val x) ∂m ∂ρ := by
    calc
      _ = ∫⁻ _ : G, ∫⁻ x, F x ∂ρ ∂m := by simp
      _ = ∫⁻ g : G, ∫⁻ x, F ((g⁻¹ : G).val x) ∂ρ ∂m := by
        apply lintegral_congr
        intro g
        let Q : V ≃ₗᵢ[ℝ] V := Unitary.linearIsometryEquiv g⁻¹
        change (∫⁻ x, F x ∂ρ) = ∫⁻ x, F (Q x) ∂ρ
        rw [← lintegral_map hF Q.continuous.measurable, hinv Q]
      _ = _ := lintegral_lintegral_swap hkernel.aemeasurable
  obtain ⟨z, hz⟩ := hsμ.exists
  rw [havg μ hμ, havg ν hν]
  calc
    _ = ∫⁻ _ : V, ∫⁻ g : G, F ((g⁻¹ : G).val z) ∂m ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hsμ] with x hx
      exact hconst x z (hx.trans hz.symm)
    _ = ∫⁻ _ : V, ∫⁻ g : G, F ((g⁻¹ : G).val z) ∂m ∂ν := by simp
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hsν] with x hx
      exact (hconst x z (hx.trans hz.symm)).symm

end PaperFormalization.Internal

namespace PaperFormalization.Internal

/-- Orthogonal invariance of the ambient pushforward of cone measure. -/
theorem section5_sphere_cone_map_isometry (d : ℕ)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
    Measure.map Q (Measure.map (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → _) ν) =
      Measure.map Subtype.val ν := by
  dsimp only
  rw [Measure.map_map Q.continuous.measurable measurable_subtype_coe]
  ext s hs
  rw [Measure.map_apply (Q.continuous.measurable.comp measurable_subtype_coe) hs,
    Measure.map_apply measurable_subtype_coe hs,
    Measure.toSphere_apply' _ ((Q.continuous.measurable.comp measurable_subtype_coe) hs),
    Measure.toSphere_apply' _ (measurable_subtype_coe hs)]
  have hi (t : Set (EuclideanSpace ℝ (Fin d))) :
      (Subtype.val '' ((Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → _) ⁻¹' t)) =
        t ∩ sphere 0 1 := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe]
  have hiQ :
      (Subtype.val '' ((fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => Q θ) ⁻¹' s)) =
        (Q ⁻¹' s) ∩ sphere 0 1 := hi (Q ⁻¹' s)
  simp only [Function.comp_def]
  rw [hiQ, hi]
  have hc : Ioo (0 : ℝ) 1 • ((Q ⁻¹' s) ∩ sphere 0 1) =
      Q ⁻¹' (Ioo (0 : ℝ) 1 • (s ∩ sphere 0 1)) := by
    ext x
    constructor
    · rintro ⟨r, hr, θ, ⟨hθs, hθ⟩, rfl⟩
      exact ⟨r, hr, Q θ, ⟨hθs, by simpa only [mem_sphere_zero_iff_norm, Q.norm_map] using hθ⟩,
        (Q.map_smul r θ).symm⟩
    · rintro ⟨r, hr, θ, ⟨hθs, hθ⟩, heq⟩
      refine ⟨r, hr, Q.symm θ, ⟨?_, ?_⟩, ?_⟩
      · simpa using hθs
      · simpa only [mem_sphere_zero_iff_norm, Q.symm.norm_map] using hθ
      · apply Q.injective
        simpa only [Q.map_smul, Q.apply_symm_apply] using heq
  rw [hc, Q.measurePreserving.measure_preimage_emb Q.toHomeomorph.measurableEmbedding]

end PaperFormalization.Internal

namespace PaperFormalization.Internal

/-- The normalized cone measure is the frozen Hausdorff probability. -/
theorem section5_sphere_cone_identification (d : ℕ) (hd : 1 ≤ d) :
    let ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
    Measure.map (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      (θ : EuclideanSpace ℝ (Fin d))) ((ν Set.univ)⁻¹ • ν) =
      PaperFormalization.Section5.section5SphereProbability d hd 1 zero_lt_one := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let ν := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  let ρ := (ν univ)⁻¹ • ν
  let μ := Measure.map (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → _) ρ
  let σ := PaperFormalization.Section5.section5SphereProbability d hd 1 zero_lt_one
  have hν0 : ν univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero volume)
  let : IsProbabilityMeasure ρ := ⟨by
    change (ν univ)⁻¹ * ν univ = 1
    exact ENNReal.inv_mul_cancel hν0 (measure_ne_top ν univ)⟩
  let : IsProbabilityMeasure σ := ⟨(section5_sphere_mass d hd 1 zero_lt_one).2.2⟩
  apply section5_sphere_invariant_probability_unique μ σ
  · intro Q
    dsimp [μ, ρ]
    rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable,
      Measure.map_smul _ Q.continuous.measurable.aemeasurable,
      section5_sphere_cone_map_isometry]
  · exact section5_sphere_isometry d hd 1 zero_lt_one
  · apply (ae_map_iff measurable_subtype_coe.aemeasurable
      (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
    exact Filter.Eventually.of_forall fun θ => mem_sphere_zero_iff_norm.mp θ.property
  · change ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure (d - 1) (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ •
        (Measure.euclideanHausdorffMeasure (d - 1)).restrict (sphere 0 1), ‖x‖ = 1
    apply Measure.ae_smul_measure
    exact (ae_restrict_mem isClosed_sphere.measurableSet).mono fun x hx => mem_sphere_zero_iff_norm.mp hx

end PaperFormalization.Internal

end
