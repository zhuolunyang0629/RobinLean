module

public import PaperFormalization.Internal.Section5LinftyBoundSmallEpsPlaneSmooth
import PaperFormalization.Internal.Section5ReducedUniqueness
import PaperFormalization.Internal.SmoothH1Norm
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-! # Lemma 5.3 for `0 < ε ≤ 1`: weighted Sobolev inequality on `H¹₀` in the plane -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem section5_linfty_i01_plane_h10_weighted_sobolev :
    ∃ S : ℝ≥0, 0 < S ∧ ∀ (ε : ℝ), 0 ≤ ε →
      ∀ u : ↥(Sobolev.h1_subspace
        (⟨Metric.ball (0 : E) 1, Metric.isOpen_ball⟩ : TopologicalSpace.Opens E)),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      let ν := (volume.restrict (Metric.ball (0 : E) 1)).withDensity
        (fun x => ENNReal.ofReal (ε + ‖x‖ ^ 2))
      eLpNorm u.val.fst 4 ν ≤ S * eLpNorm u.val.snd 2 ν := by
  let B : TopologicalSpace.Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let m := volume.restrict (Metric.ball (0 : E) 1)
  let H := ↥(Sobolev.h1_subspace B)
  exact section5_linfty_i01_plane_smooth_weighted_sobolev.elim fun C hC => by
    refine ⟨C, hC.1, ?_⟩
    intro ε hε u hu ν
    let a : E → ℝ := fun x => ε + ‖x‖ ^ 2
    let w : E → ℝ := fun x => Real.sqrt (a x)
    have hac : Continuous a := by fun_prop
    have hwc : Continuous w := hac.sqrt
    have hap (x : E) : 0 ≤ a x := add_nonneg hε (sq_nonneg _)
    have hb : ∀ᵐ x ∂m, |w x| ≤ Real.sqrt (ε + 1) := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have hx1 : ‖x‖ ≤ 1 := (show ‖x‖ < 1 by simpa using hx).le
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      apply Real.sqrt_le_sqrt
      dsimp only [a]
      have hx2 : ‖x‖ ^ 2 ≤ (1 : ℝ) := (pow_le_pow_left₀ (norm_nonneg x) hx1 2).trans_eq (one_pow 2)
      exact add_le_add le_rfl hx2
    exact (section5_exists_bounded_multiplier w hwc.aestronglyMeasurable _ hb).elim fun T hT => by
      have hTnorm (g : Lp E 2 m) : eLpNorm g 2 ν = ‖T g‖ₑ := by
        have hgν : AEStronglyMeasurable g ν :=
          (Lp.aestronglyMeasurable g).mono_ac (withDensity_absolutelyContinuous m _)
        have hnorm (f : E → E) (μ : Measure E) (hf : AEStronglyMeasurable f μ) :
            eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
          simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat] using
            eLpNorm_nnreal_pow_eq_lintegral (by norm_num : (2 : ℝ≥0) ≠ 0) hf
        apply ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0)
        change eLpNorm g 2 ν ^ (2 : ℝ) = ‖T g‖ₑ ^ (2 : ℝ)
        rw [hnorm (g : E → E) ν hgν, Lp.enorm_def,
          hnorm ((T g) : E → E) m (Lp.aestronglyMeasurable (T g))]
        rw [lintegral_withDensity_eq_lintegral_mul₀ (μ := m)
          (hac.measurable.ennreal_ofReal.aemeasurable) ((Lp.aestronglyMeasurable g).enorm.pow_const (2 : ℝ))]
        apply lintegral_congr_ae
        filter_upwards [hT g] with x hx
        rw [hx, enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        change ENNReal.ofReal (a x) * ‖g x‖ₑ ^ (2 : ℝ) =
          ‖w x‖ₑ ^ (2 : ℝ) * ‖g x‖ₑ ^ (2 : ℝ)
        congr 1
        dsimp only [w]
        rw [Real.enorm_of_nonneg (Real.sqrt_nonneg _), ENNReal.rpow_two, pow_two,
          ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← pow_two, Real.sq_sqrt (hap x)]
      let A : Set H := {z | ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        tsupport f ⊆ (B : Set E) ∧ f =ᵐ[m] z.val.fst}
      have htest : ∀ z ∈ A, eLpNorm z.val.fst 4 ν ≤ (C : ℝ≥0∞) * ‖T z.val.snd‖ₑ := by
        intro z hz
        exact hz.elim fun f hf => by
          have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
          have hg := ae_eq_gradient_of_h1_representative_of_contDiff z hf1 hf.2.2.2.symm
          let νall : Measure E := volume.withDensity (fun x => ENNReal.ofReal (a x))
          have hν : ν = νall.restrict (B : Set E) := by
            exact (restrict_withDensity B.isOpen.measurableSet (fun x => ENNReal.ofReal (a x))).symm
          have hsupp : Function.support f ⊆ (B : Set E) := (subset_tsupport f).trans hf.2.2.1
          have hgsupp : Function.support (gradient f) ⊆ (B : Set E) :=
            (subset_tsupport (gradient f)).trans
              ((tsupport_comp_subset (map_zero (InnerProductSpace.toDual ℝ E).symm)
                (fderiv ℝ f)).trans ((tsupport_fderiv_subset ℝ).trans hf.2.2.1))
          have hleft : eLpNorm f 4 ν = eLpNorm f 4 νall := by
            rw [hν, ← eLpNorm_indicator_eq_eLpNorm_restrict B.isOpen.measurableSet.nullMeasurableSet,
              Set.indicator_eq_self.mpr hsupp]
          have hright : eLpNorm (gradient f) 2 ν = eLpNorm (gradient f) 2 νall := by
            rw [hν, ← eLpNorm_indicator_eq_eLpNorm_restrict B.isOpen.measurableSet.nullMeasurableSet,
              Set.indicator_eq_self.mpr hgsupp]
          have hfν : f =ᵐ[ν] (z.val.fst : E → ℝ) :=
            hf.2.2.2.filter_mono ((withDensity_absolutelyContinuous m (fun x => ENNReal.ofReal (a x))).ae_le)
          have hgν : (z.val.snd : E → E) =ᵐ[ν] gradient f :=
            hg.filter_mono ((withDensity_absolutelyContinuous m (fun x => ENNReal.ofReal (a x))).ae_le)
          rw [← hTnorm]
          calc
            eLpNorm z.val.fst 4 ν = eLpNorm f 4 ν := (eLpNorm_congr_ae hfν).symm
            _ = eLpNorm f 4 νall := hleft
            _ ≤ (C : ℝ≥0∞) * eLpNorm (gradient f) 2 νall := hC.2 ε hε f hf1 hf.2.1
            _ = (C : ℝ≥0∞) * eLpNorm (gradient f) 2 ν := by rw [hright]
            _ = (C : ℝ≥0∞) * eLpNorm z.val.snd 2 ν := by rw [eLpNorm_congr_ae hgν]
      exact (mem_closure_iff_seq_limit.mp hu).elim fun z hz => by
        have hP : Tendsto (fun j => (z j).val.fst) atTop (𝓝 u.val.fst) :=
          ((WithLp.continuous_fst 2 _ _).tendsto u.val).comp
            ((continuous_subtype_val.tendsto u).comp hz.2)
        have hD : Tendsto (fun j => (z j).val.snd) atTop (𝓝 u.val.snd) :=
          ((WithLp.continuous_snd 2 _ _).tendsto u.val).comp
            ((continuous_subtype_val.tendsto u).comp hz.2)
        exact (tendstoInMeasure_of_tendsto_Lp hP).exists_seq_tendsto_ae.elim fun ns hns => by
          have hlim : ∀ᵐ x ∂ν, Tendsto (fun j => (z (ns j)).val.fst x) atTop (𝓝 (u.val.fst x)) :=
            hns.2.filter_mono ((withDensity_absolutelyContinuous m _).ae_le)
          have hr : Tendsto (fun j => (C : ℝ≥0∞) * ‖T (z (ns j)).val.snd‖ₑ)
              atTop (𝓝 ((C : ℝ≥0∞) * ‖T u.val.snd‖ₑ)) :=
            ENNReal.Tendsto.const_mul
              ((T.continuous.tendsto _).comp (hD.comp hns.1.tendsto_atTop)).enorm
              (Or.inr ENNReal.coe_ne_top)
          rw [hTnorm]
          calc
            eLpNorm u.val.fst 4 ν ≤ atTop.liminf (fun j => eLpNorm (z (ns j)).val.fst 4 ν) :=
              Lp.eLpNorm_lim_le_liminf_eLpNorm
                (fun j => (Lp.aestronglyMeasurable _).mono_ac (withDensity_absolutelyContinuous m _))
                _ ((Lp.aestronglyMeasurable _).mono_ac (withDensity_absolutelyContinuous m _)) hlim
            _ ≤ atTop.liminf (fun j => (C : ℝ≥0∞) * ‖T (z (ns j)).val.snd‖ₑ) :=
              liminf_le_liminf (.of_forall fun j => htest _ (hz.1 _))
            _ = _ := hr.liminf_eq

theorem section5_linfty_i01_h10_weighted_sobolev_two_le
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ S : ℝ≥0, 0 < S ∧ ∀ (ε : ℝ), 0 ≤ ε →
      ∀ u : ↥(Sobolev.h1_subspace
        (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩ :
          TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      let ν := (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).withDensity
        (fun x => ENNReal.ofReal (ε + ‖x‖ ^ 2))
      eLpNorm u.val.fst (ENNReal.ofReal (2 + 4 / (d : ℝ))) ν ≤
        S * eLpNorm u.val.snd 2 ν := by
  by_cases hd3 : 3 ≤ d
  · exact (section5_linfty_i01_h10_weighted_sobolev d hd3).imp fun S hS =>
      ⟨hS.1, fun ε hε => hS.2 ε hε⟩
  · have heq : d = 2 := by omega
    subst d
    simpa only [Nat.cast_ofNat, show (2 : ℝ) + 4 / 2 = 4 by norm_num,
      ENNReal.ofReal_ofNat] using section5_linfty_i01_plane_h10_weighted_sobolev

end PaperFormalization.Internal

end
