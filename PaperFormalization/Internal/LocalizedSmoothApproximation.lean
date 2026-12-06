module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import PaperFormalization.Internal.LocalizedTranslationNeighborhood
import PaperFormalization.Internal.NeighborhoodSmoothApproximation
import PaperFormalization.Internal.L2TranslationContinuity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Smooth approximation of one inward-shift localization

A weak H¹ pair on a bounded open domain can be localized by a smooth cutoff
inside an inward-shift patch. Small translations of the literal indicator
extensions and smoothing on the resulting neighborhood give simultaneous
scalar and product-rule gradient approximation on the original domain.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter PaperFormalization.Sobolev
open scoped ContDiff Topology

namespace PaperFormalization.Internal

/-- A smooth localization supported in half of an inward-shift patch admits
ambient smooth compact approximation of both its scalar and weak-gradient
components in the actual restricted real L² seminorm. -/
theorem exists_contDiff_compact_approx_of_local_inward_shift
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ρ η : ℝ}
    (v : EuclideanSpace ℝ (Fin d))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hfg : has_weak_gradient_on Ω f g)
    (hf : MemLp f 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : MemLp g 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ Metric.ball x (ρ / 2))
    (hρ : 0 < ρ) (hη : 0 < η) (hv : ‖v‖ = 1)
    (hshift : ∀ z ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩
        Metric.ball x ρ,
      ∀ t ∈ Set.Ioo (0 : ℝ) η,
        z + t • v ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      MemLp F 2 volume ∧ MemLp (gradient F) 2 volume ∧
      (eLpNorm (fun z ↦ F z - χ z * f z) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal < δ ∧
      (eLpNorm
        (fun z ↦ gradient F z - (χ z • g z + f z • gradient χ z)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal < δ := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let p : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ χ z * f z
  let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ χ z • g z + f z • gradient χ z
  let p₀ : EuclideanSpace ℝ (Fin d) → ℝ :=
    (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator p
  let q₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator q
  have hcχ : HasCompactSupport χ :=
    (isCompact_closedBall x (ρ / 2)).of_isClosed_subset (isClosed_tsupport χ)
      (hsχ.trans Metric.ball_subset_closedBall)
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hgrad_cont : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hχ1.continuous_fderiv one_ne_zero)
  have hgrad_compact : HasCompactSupport (gradient χ) :=
    (hcχ.fderiv ℝ).comp_left
      (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)
  have hχtop : MemLp χ ⊤ μ :=
    hχ.continuous.memLp_top_of_hasCompactSupport hcχ μ
  have hgradtop : MemLp (gradient χ) ⊤ μ :=
    hgrad_cont.memLp_top_of_hasCompactSupport hgrad_compact μ
  have hp : MemLp p 2 μ := hχtop.mul hf
  have hq : MemLp q 2 μ := (hχtop.smul hg).add (hf.smul hgradtop)
  have hp₀ : MemLp p₀ 2 volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hp
  have hq₀ : MemLp q₀ 2 volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hq
  have hp₀eq : p₀ =ᵐ[μ] p :=
    indicator_ae_eq_restrict Ω.isOpen.measurableSet.nullMeasurableSet
  have hq₀eq : q₀ =ᵐ[μ] q :=
    indicator_ae_eq_restrict Ω.isOpen.measurableSet.nullMeasurableSet
  have hδhalf : 0 < δ / 2 := half_pos hδ
  have hpath : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ t • v) :=
      (continuous_id : Continuous (fun t : ℝ ↦ t)).smul
        (continuous_const : Continuous (fun _ : ℝ ↦ v))
    simpa only [zero_smul] using hcont.tendsto (0 : ℝ)
  have hp_event : ∀ᶠ t : ℝ in 𝓝 0,
      (eLpNorm (fun z ↦ p₀ (z + t • v) - p₀ z) 2 volume).toReal < δ / 2 :=
    ((tendsto_eLpNorm_comp_add_right_sub_toReal_zero hp₀).comp hpath).eventually
      (Iio_mem_nhds hδhalf)
  have hq_event : ∀ᶠ t : ℝ in 𝓝 0,
      (eLpNorm (fun z ↦ q₀ (z + t • v) - q₀ z) 2 volume).toReal < δ / 2 :=
    ((tendsto_eLpNorm_comp_add_right_sub_toReal_zero hq₀).comp hpath).eventually
      (Iio_mem_nhds hδhalf)
  obtain ⟨ε, hε, herrors⟩ := Metric.eventually_nhds_iff.mp (hp_event.and hq_event)
  obtain ⟨t, ht0, ht⟩ := exists_between (lt_min hε (lt_min hη (half_pos hρ)))
  have htε : t < ε := ht.trans_le (min_le_left _ _)
  have htη : t < η := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htρ : t < ρ / 2 := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have ha : ‖t • v‖ < ρ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hv, mul_one]
    exact htρ
  have htball : dist t (0 : ℝ) < ε := by
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht0] using htε
  obtain ⟨hp_shift, hq_shift⟩ := herrors htball
  let P : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ p₀ (z + t • v)
  let Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ q₀ (z + t • v)
  obtain ⟨V, hΩV, hP, hQ, hPQ⟩ :=
    exists_open_h1_pair_of_local_inward_shift (t • v) hfg hf hg hχ hsχ ha
      (fun z hz ↦ hshift z hz t ⟨ht0, htη⟩)
  obtain ⟨F, hFdiff, hFcompact, hF, hGF, hFP, hFQ⟩ :=
    exists_contDiff_compact_approx_of_weak_gradient_neighborhood
      hΩ hΩV hP hQ hPQ hδhalf
  have hPp_ae : (fun z ↦ P z - p z) =ᵐ[μ] (fun z ↦ P z - p₀ z) := by
    filter_upwards [hp₀eq] with z hz
    rw [hz]
  have hQq_ae : (fun z ↦ Q z - q z) =ᵐ[μ] (fun z ↦ Q z - q₀ z) := by
    filter_upwards [hq₀eq] with z hz
    rw [hz]
  have hPp : MemLp (fun z ↦ P z - p z) 2 μ := (hP.restrict _).sub hp
  have hQq : MemLp (fun z ↦ Q z - q z) 2 μ := (hQ.restrict _).sub hq
  have hPp₀ : MemLp (fun z ↦ P z - p₀ z) 2 volume := hP.sub hp₀
  have hQq₀ : MemLp (fun z ↦ Q z - q₀ z) 2 volume := hQ.sub hq₀
  have hp_le : (eLpNorm (fun z ↦ P z - p z) 2 μ).toReal ≤
      (eLpNorm (fun z ↦ P z - p₀ z) 2 volume).toReal := by
    apply (ENNReal.toReal_le_toReal hPp.eLpNorm_ne_top hPp₀.eLpNorm_ne_top).mpr
    rw [eLpNorm_congr_ae hPp_ae]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hq_le : (eLpNorm (fun z ↦ Q z - q z) 2 μ).toReal ≤
      (eLpNorm (fun z ↦ Q z - q₀ z) 2 volume).toReal := by
    apply (ENNReal.toReal_le_toReal hQq.eLpNorm_ne_top hQq₀.eLpNorm_ne_top).mpr
    rw [eLpNorm_congr_ae hQq_ae]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hp_triangle : (eLpNorm (fun z ↦ F z - p z) 2 μ).toReal ≤
      (eLpNorm (fun z ↦ F z - P z) 2 μ).toReal +
        (eLpNorm (fun z ↦ P z - p z) 2 μ).toReal :=
    lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (hF.restrict _) (hP.restrict _) one_le_two
  have hq_triangle : (eLpNorm (fun z ↦ gradient F z - q z) 2 μ).toReal ≤
      (eLpNorm (fun z ↦ gradient F z - Q z) 2 μ).toReal +
        (eLpNorm (fun z ↦ Q z - q z) 2 μ).toReal :=
    lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (hGF.restrict _) (hQ.restrict _) one_le_two
  refine ⟨F, hFdiff, hFcompact, hF, hGF, ?_, ?_⟩
  · have hsum := hp_triangle.trans_lt (add_lt_add hFP (hp_le.trans_lt hp_shift))
    simpa only [add_halves] using hsum
  · have hsum := hq_triangle.trans_lt (add_lt_add hFQ (hq_le.trans_lt hq_shift))
    simpa only [add_halves] using hsum

end PaperFormalization.Internal

end
