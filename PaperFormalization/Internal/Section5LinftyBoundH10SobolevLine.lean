module

public import PaperFormalization.Frozen.Section5H10
public import PaperFormalization.Internal.Section5LinftyBoundSmoothLine
import PaperFormalization.Internal.SmoothH1Norm
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The one-dimensional endpoint on the actual H10 closure -/

set_option autoImplicit false

public section


open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- On one-dimensional finite-volume open sets, the actual H¹₀ closure satisfies
the endpoint estimate with an explicit domain-only coefficient. -/
theorem section5_linfty_h10_sobolev_line
    (B : O 1) [IsFiniteMeasure (volume.restrict (B : Set (E 1)))] :
    ∀ (u : ↥(Sobolev.h1_subspace B)),
      section5_mem_h10 B u →
      eLpNorm u.val.fst ∞ (volume.restrict (B : Set (E 1))) ≤
        ((volume.restrict (B : Set (E 1))) Set.univ) ^ (1 / 2 : ℝ) * eLpNorm u.val.snd 2 (volume.restrict (B : Set (E 1))) := by
  let m := volume.restrict (B : Set (E 1))
  let H := ↥(Sobolev.h1_subspace B)
  let V := (m Set.univ).toNNReal
  let C : ℝ≥0 := V ^ (1 / 2 : ℝ)
  have hpow : (C : ℝ≥0∞) = (m Set.univ) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num),
      ENNReal.coe_toNNReal (measure_lt_top m Set.univ).ne]
  intro u hu
  rw [← hpow]
  let S : Set H := {z | ∃ f : E 1 → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    tsupport f ⊆ (B : Set (E 1)) ∧ f =ᵐ[m] z.val.fst}
  have htest : ∀ z ∈ S, eLpNorm z.val.fst ∞ m ≤ (C : ℝ≥0∞) * eLpNorm z.val.snd 2 m := by
    intro z hz
    exact hz.elim fun f hf => by
      have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
      have hgrad := ae_eq_gradient_of_h1_representative_of_contDiff z hf1 hf.2.2.2.symm
      have hgns := section5_linfty_smooth_line_endpoint f hf1 hf.2.1
      have hsupp : Function.support f ⊆ (B : Set (E 1)) :=
        (subset_tsupport f).trans hf.2.2.1
      have hdsupp : Function.support (fderiv ℝ f) ⊆ (B : Set (E 1)) :=
        (subset_tsupport (fderiv ℝ f)).trans ((tsupport_fderiv_subset ℝ).trans hf.2.2.1)
      have hnormf : eLpNorm f ∞ m = eLpNorm f ∞ volume := by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict B.isOpen.measurableSet.nullMeasurableSet,
          Set.indicator_eq_self.mpr hsupp]
      have hnormd (p : ℝ≥0∞) : eLpNorm (fderiv ℝ f) p m = eLpNorm (fderiv ℝ f) p volume := by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict B.isOpen.measurableSet.nullMeasurableSet,
          Set.indicator_eq_self.mpr hdsupp]
      have hderiv : eLpNorm (fderiv ℝ f) 2 m = eLpNorm z.val.snd 2 m := by
        apply eLpNorm_congr_norm_ae (hf1.continuous_fderiv one_ne_zero).aestronglyMeasurable
          (Lp.aestronglyMeasurable z.val.snd)
        filter_upwards [hgrad] with x hx
        rw [hx]
        exact ((InnerProductSpace.toDual ℝ (E 1)).symm.norm_map _).symm
      have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (p := (1 : ℝ≥0∞)) (q := 2) (by norm_num)
        (show AEStronglyMeasurable (fderiv ℝ f) m from
          (hf1.continuous_fderiv one_ne_zero).aestronglyMeasurable)
      norm_num only [ENNReal.toReal_one, ENNReal.toReal_ofNat, one_div,
        inv_one, show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num] at hcmp
      rw [← eLpNorm_congr_ae hf.2.2.2, hnormf]
      calc
        eLpNorm f ∞ volume ≤ eLpNorm (fderiv ℝ f) 1 volume := hgns
        _ = eLpNorm (fderiv ℝ f) 1 m := by rw [hnormd]
        _ ≤ eLpNorm (fderiv ℝ f) 2 m * (m Set.univ) ^ (1 / 2 : ℝ) := hcmp
        _ = (C : ℝ≥0∞) * eLpNorm z.val.snd 2 m := by rw [hderiv, hpow]; ring
  have hseq : ∃ z : ℕ → H, (∀ j, z j ∈ S) ∧ Tendsto z atTop (𝓝 u) :=
    mem_closure_iff_seq_limit.mp hu
  exact hseq.elim fun z hz => by
    have hP : Tendsto (fun j => (z j).val.fst) atTop (𝓝 u.val.fst) :=
      ((WithLp.continuous_fst 2 _ _).tendsto u.val).comp
        ((continuous_subtype_val.tendsto u).comp hz.2)
    have hD : Tendsto (fun j => (z j).val.snd) atTop (𝓝 u.val.snd) :=
      ((WithLp.continuous_snd 2 _ _).tendsto u.val).comp
        ((continuous_subtype_val.tendsto u).comp hz.2)
    exact (tendstoInMeasure_of_tendsto_Lp hP).exists_seq_tendsto_ae.elim fun ns hns => by
      have hr : Tendsto (fun j => (C : ℝ≥0∞) * eLpNorm (z (ns j)).val.snd 2 m)
          atTop (𝓝 ((C : ℝ≥0∞) * eLpNorm u.val.snd 2 m)) := by
        have ht := (hD.comp hns.1.tendsto_atTop).enorm
        simp only [Lp.enorm_def] at ht
        exact ENNReal.Tendsto.const_mul ht (Or.inr ENNReal.coe_ne_top)
      calc
        eLpNorm u.val.fst ∞ m ≤ atTop.liminf (fun j => eLpNorm (z (ns j)).val.fst ∞ m) :=
          Lp.eLpNorm_lim_le_liminf_eLpNorm (fun j => Lp.aestronglyMeasurable _)
            u.val.fst (Lp.aestronglyMeasurable _) hns.2
        _ ≤ atTop.liminf (fun j => (C : ℝ≥0∞) * eLpNorm (z (ns j)).val.snd 2 m) :=
          liminf_le_liminf (.of_forall fun j => htest _ (hz.1 _))
        _ = _ := hr.liminf_eq

end PaperFormalization.Internal

end
