module

public import PaperFormalization.Frozen.Section5H10
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import PaperFormalization.Internal.SmoothH1Norm
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Critical unweighted Sobolev transfer to the actual H10 closure -/

set_option autoImplicit false

public section
open MeasureTheory Filter
open scoped ContDiff Topology ENNReal NNReal
open PaperFormalization PaperFormalization.Section5
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (E d))

/-- The unweighted critical Sobolev estimate on the literal H¹₀ closure. -/
theorem section5_linfty_h10_sobolev
    (d : ℕ) (hd : 3 ≤ d) (B : O d)
    (u : ↥(Sobolev.h1_subspace B)) (hu : section5_mem_h10 B u) :
    eLpNorm u.val.fst ((2 * d / (d - 2) : ℝ≥0) : ℝ≥0∞)
      (volume.restrict (B : Set (E d))) ≤
    eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (E d)) 2 *
      eLpNorm u.val.snd 2 (volume.restrict (B : Set (E d))) := by
  let m := volume.restrict (B : Set (E d))
  let H := ↥(Sobolev.h1_subspace B)
  let q : ℝ≥0 := 2 * d / (d - 2)
  let C := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (E d)) 2
  have hd2 : (2 : ℝ≥0) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hdR : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hq : (q : ℝ)⁻¹ = (2 : ℝ)⁻¹ - (d : ℝ)⁻¹ := by
    dsimp only [q]
    rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hd2]
    push_cast
    field_simp
  let S : Set H := {z | ∃ f : E d → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    tsupport f ⊆ (B : Set (E d)) ∧ f =ᵐ[m] z.val.fst}
  have htest : ∀ z ∈ S, eLpNorm z.val.fst q m ≤ (C : ℝ≥0∞) * eLpNorm z.val.snd 2 m := by
    intro z hz
    exact hz.elim fun f hf => by
      have hgrad := ae_eq_gradient_of_h1_representative_of_contDiff z
        (hf.1.of_le (by simp)) hf.2.2.2.symm
      have hgns := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure (E d))
        (hf.1.of_le (by simp)) hf.2.1 (p := 2) (p' := q) (by norm_num)
        (by simpa using (show 0 < d by omega)) (by simpa using hq)
      norm_num only [ENNReal.coe_ofNat] at hgns
      have hsupp : Function.support f ⊆ (B : Set (E d)) :=
        (subset_tsupport f).trans hf.2.2.1
      have hdsupp : Function.support (fderiv ℝ f) ⊆ (B : Set (E d)) :=
        (subset_tsupport (fderiv ℝ f)).trans ((tsupport_fderiv_subset ℝ).trans hf.2.2.1)
      have hnormf : eLpNorm f q m = eLpNorm f q volume := by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict B.isOpen.measurableSet.nullMeasurableSet,
          Set.indicator_eq_self.mpr hsupp]
      have hnormd : eLpNorm (fderiv ℝ f) 2 m = eLpNorm (fderiv ℝ f) 2 volume := by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict B.isOpen.measurableSet.nullMeasurableSet,
          Set.indicator_eq_self.mpr hdsupp]
      have hderiv : eLpNorm (fderiv ℝ f) 2 m = eLpNorm z.val.snd 2 m := by
        apply eLpNorm_congr_norm_ae
          ((hf.1.of_le (by simp) : ContDiff ℝ 1 f).continuous_fderiv one_ne_zero).aestronglyMeasurable
          (Lp.aestronglyMeasurable z.val.snd)
        filter_upwards [hgrad] with x hx
        rw [hx]
        exact ((InnerProductSpace.toDual ℝ (E d)).symm.norm_map _).symm
      rw [← eLpNorm_congr_ae hf.2.2.2, hnormf]
      rw [← hnormd, hderiv] at hgns
      exact hgns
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
        eLpNorm u.val.fst q m ≤ atTop.liminf
            (fun j => eLpNorm (z (ns j)).val.fst q m) :=
          Lp.eLpNorm_lim_le_liminf_eLpNorm (fun j => Lp.aestronglyMeasurable _)
            u.val.fst (Lp.aestronglyMeasurable _) hns.2
        _ ≤ atTop.liminf (fun j => (C : ℝ≥0∞) * eLpNorm (z (ns j)).val.snd 2 m) :=
          liminf_le_liminf (.of_forall fun j => htest _ (hz.1 _))
        _ = _ := hr.liminf_eq

end PaperFormalization.Internal

end
