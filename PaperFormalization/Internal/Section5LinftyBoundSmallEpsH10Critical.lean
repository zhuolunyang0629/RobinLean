module

public import PaperFormalization.Internal.Section5LinftyBoundSobolev
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import PaperFormalization.Frozen.Section5H10
import PaperFormalization.Internal.Section5ReducedUniqueness
import PaperFormalization.Internal.SmoothH1Norm
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # I01 H10Critical -/

public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The critical estimate for r times an actual H10 function, with the
constant chosen before the function. No regular representative is assumed. -/
theorem section5_linfty_i01_h10_radial_critical
    (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ u : ↥(Sobolev.h1_subspace (⟨Metric.ball (0 : E d) 1, Metric.isOpen_ball⟩ : O d)),
      section5_mem_h10 ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u →
      eLpNorm (fun x => ‖x‖ * u.val.fst x) ((2 * d / (d - 2) : ℝ≥0) : ℝ≥0∞)
        (volume.restrict (Metric.ball 0 1)) ≤
      C * eLpNorm (fun x => ‖x‖ * ‖u.val.snd x‖) 2
        (volume.restrict (Metric.ball 0 1)) := by
  let B : O d := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let m := volume.restrict (Metric.ball (0 : E d) 1)
  let H := ↥(Sobolev.h1_subspace B)
  let q : ℝ≥0 := 2 * d / (d - 2)
  have hb : ∀ᵐ x ∂m, |‖x‖| ≤ 1 := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    simpa only [abs_norm] using (show ‖x‖ < 1 by simpa using hx).le
  exact (section5_exists_bounded_multiplier (fun x : E d => ‖x‖)
    measurable_norm.aestronglyMeasurable 1 hb).elim fun T hT => by
    have hTnorm (f : Lp (E d) 2 m) :
        eLpNorm (fun x => ‖x‖ * ‖f x‖) 2 m = ‖T f‖ₑ := by
      rw [Lp.enorm_def]
      apply eLpNorm_congr_norm_ae
        (measurable_norm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).norm)
        (Lp.aestronglyMeasurable (T f))
      filter_upwards [hT f] with x hx
      change ‖‖x‖ * ‖f x‖‖ = ‖(T f) x‖
      rw [hx, norm_smul, Real.norm_of_nonneg (norm_nonneg x),
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg _))]
    exact (section5_linfty_exists_smooth_weighted_sobolev d hd).elim fun C hC => by
      refine ⟨C, hC.1, ?_⟩
      intro u hu
      let S : Set H := {z | ∃ f : E d → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        tsupport f ⊆ (B : Set (E d)) ∧ f =ᵐ[m] z.val.fst}
      have htest : ∀ z ∈ S,
          eLpNorm (fun x => ‖x‖ * z.val.fst x) q m ≤ (C : ℝ≥0∞) * ‖T z.val.snd‖ₑ := by
        intro z hz
        exact hz.elim fun f hf => by
          have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
          have hg := ae_eq_gradient_of_h1_representative_of_contDiff z hf1 hf.2.2.2.symm
          have hsubgrad : tsupport (gradient f) ⊆ tsupport f :=
            (tsupport_comp_subset (map_zero (InnerProductSpace.toDual ℝ (E d)).symm)
              (fderiv ℝ f)).trans (tsupport_fderiv_subset ℝ)
          have hleft : eLpNorm (fun x => ‖x‖ * f x) q m =
              eLpNorm (fun x => ‖x‖ * f x) q volume := by
            dsimp only [m]
            rw [← eLpNorm_indicator_eq_eLpNorm_restrict
              (Metric.isOpen_ball.measurableSet : MeasurableSet (Metric.ball (0 : E d) 1)).nullMeasurableSet]
            congr 1
            apply Set.indicator_eq_self.mpr
            intro x hx
            exact hf.2.2.1 (subset_tsupport f (mul_ne_zero_iff.mp hx).2)
          have hright : eLpNorm (fun x => ‖x‖ * ‖gradient f x‖) 2 m =
              eLpNorm (fun x => ‖x‖ * ‖gradient f x‖) 2 volume := by
            dsimp only [m]
            rw [← eLpNorm_indicator_eq_eLpNorm_restrict
              (Metric.isOpen_ball.measurableSet : MeasurableSet (Metric.ball (0 : E d) 1)).nullMeasurableSet]
            congr 1
            apply Set.indicator_eq_self.mpr
            intro x hx
            exact hf.2.2.1 (hsubgrad (subset_tsupport (gradient f)
              (norm_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).2)))
          have hfval : eLpNorm (fun x => ‖x‖ * f x) q m =
              eLpNorm (fun x => ‖x‖ * z.val.fst x) q m :=
            eLpNorm_congr_ae (hf.2.2.2.mono fun x hx => congrArg (fun t : ℝ => ‖x‖ * t) hx)
          have hfgrad : eLpNorm (fun x => ‖x‖ * ‖gradient f x‖) 2 m =
              eLpNorm (fun x => ‖x‖ * ‖z.val.snd x‖) 2 m := by
            apply eLpNorm_congr_ae
            filter_upwards [hg] with x hx
            rw [hx]
          rw [← hTnorm, ← hfval, hleft]
          have hsob := hC.2 f hf1 hf.2.1
          rw [← hright, hfgrad] at hsob
          exact hsob
      exact (mem_closure_iff_seq_limit.mp hu).elim fun z hz => by
        have hP : Tendsto (fun j => (z j).val.fst) atTop (𝓝 u.val.fst) :=
          ((WithLp.continuous_fst 2 _ _).tendsto u.val).comp
            ((continuous_subtype_val.tendsto u).comp hz.2)
        have hD : Tendsto (fun j => (z j).val.snd) atTop (𝓝 u.val.snd) :=
          ((WithLp.continuous_snd 2 _ _).tendsto u.val).comp
            ((continuous_subtype_val.tendsto u).comp hz.2)
        exact (tendstoInMeasure_of_tendsto_Lp hP).exists_seq_tendsto_ae.elim fun ns hns => by
          have hlim : ∀ᵐ x ∂m, Tendsto (fun j => ‖x‖ * (z (ns j)).val.fst x)
              atTop (𝓝 (‖x‖ * u.val.fst x)) := by
            filter_upwards [hns.2] with x hx
            exact hx.const_mul ‖x‖
          have hr : Tendsto (fun j => (C : ℝ≥0∞) * ‖T (z (ns j)).val.snd‖ₑ)
              atTop (𝓝 ((C : ℝ≥0∞) * ‖T u.val.snd‖ₑ)) :=
            ENNReal.Tendsto.const_mul
              ((T.continuous.tendsto _).comp (hD.comp hns.1.tendsto_atTop)).enorm
              (Or.inr ENNReal.coe_ne_top)
          rw [hTnorm]
          calc
            eLpNorm (fun x => ‖x‖ * u.val.fst x) q m ≤
                atTop.liminf (fun j => eLpNorm (fun x => ‖x‖ * (z (ns j)).val.fst x) q m) :=
              Lp.eLpNorm_lim_le_liminf_eLpNorm
                (fun j => measurable_norm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
                _ (measurable_norm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) hlim
            _ ≤ atTop.liminf (fun j => (C : ℝ≥0∞) * ‖T (z (ns j)).val.snd‖ₑ) :=
              liminf_le_liminf (.of_forall fun j => htest _ (hz.1 _))
            _ = _ := hr.liminf_eq

end PaperFormalization.Internal

end
