module

public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Sets.Opens
import PaperFormalization.Internal.H1InteriorCutoff
import PaperFormalization.Internal.LocalizationUniform
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Shifted scalar localization bound

The shifted cutoff product is bounded in restricted L² by its multiplier bound
and the H¹ scalar difference, uniformly over the translation.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev
open scoped ContDiff BigOperators NNReal

namespace PaperFormalization.Internal

/-- Shifted localization is L² bounded by the multiplier supremum and the
scalar H¹ difference norm. -/
theorem localization_pieces_shifted_scalar_norm_bound
    {d : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    ∀ (χ : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ), Continuous χ → 0 ≤ M →
    (∀ x, |χ x| ≤ M) → ∀ (a : EuclideanSpace ℝ (Fin d))
      (u v : h1_subspace W),
    (eLpNorm (fun z ↦ (W : Set (EuclideanSpace ℝ (Fin d))).indicator
      (fun y ↦ χ y * (u.val.fst y - v.val.fst y)) (z + a)) 2
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
      M * ‖u.val.fst - v.val.fst‖ := by
  intro χ M hχ hM hχbound a u v
  let μ := volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ u.val.fst z - v.val.fst z
  let p : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ χ z * f z
  let p0 : EuclideanSpace ℝ (Fin d) → ℝ :=
    (W : Set (EuclideanSpace ℝ (Fin d))).indicator p
  have hf : MemLp f 2 μ := (Lp.memLp u.val.fst).sub (Lp.memLp v.val.fst)
  have hχasm : AEStronglyMeasurable χ μ := hχ.aestronglyMeasurable
  have hχtop : MemLp χ ⊤ μ :=
    memLp_top_of_bound hχasm M (ae_of_all μ fun z ↦ by
      simpa only [Real.norm_eq_abs] using hχbound z)
  have hp : MemLp p 2 μ := by
    change MemLp (χ * f) 2 μ
    exact hχtop.mul hf
  have hp0 : MemLp p0 2 volume :=
    (memLp_indicator_iff_restrict W.isOpen.measurableSet.nullMeasurableSet).mpr hp
  have hT : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin d) ↦ z + a)
      volume volume := measurePreserving_add_right volume a
  have hFwhole : eLpNorm
      (fun z ↦ (W : Set (EuclideanSpace ℝ (Fin d))).indicator
        (fun y ↦ χ y * (u.val.fst y - v.val.fst y)) (z + a)) 2 volume =
      eLpNorm p 2 μ := by
    calc
      eLpNorm
          (fun z ↦ (W : Set (EuclideanSpace ℝ (Fin d))).indicator
            (fun y ↦ χ y * (u.val.fst y - v.val.fst y)) (z + a)) 2 volume =
          eLpNorm (p0 ∘ fun z ↦ z + a) 2 volume := rfl
      _ = eLpNorm p0 2 volume := eLpNorm_comp_measurePreserving hp0.aestronglyMeasurable hT
      _ = eLpNorm p 2 μ :=
        eLpNorm_indicator_eq_eLpNorm_restrict W.isOpen.measurableSet.nullMeasurableSet
  have hFnorm : eLpNorm
      (fun z ↦ (W : Set (EuclideanSpace ℝ (Fin d))).indicator
        (fun y ↦ χ y * (u.val.fst y - v.val.fst y)) (z + a)) 2 μ ≤
      eLpNorm p 2 μ := by
    calc
      _ ≤ eLpNorm
          (fun z ↦ (W : Set (EuclideanSpace ℝ (Fin d))).indicator
            (fun y ↦ χ y * (u.val.fst y - v.val.fst y)) (z + a)) 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm p 2 μ := hFwhole
  have hχsup : eLpNorm χ ⊤ μ ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top hχasm]
    exact eLpNormEssSup_le_of_ae_bound
      (ae_of_all μ fun z ↦ by simpa only [Real.norm_eq_abs] using hχbound z)
  have hprod : eLpNorm p 2 μ ≤ eLpNorm χ ⊤ μ * eLpNorm f 2 μ := by
    simpa using
      eLpNorm_le_eLpNorm_top_mul_eLpNorm
        (p := 2) (b := (· * ·)) (c := 1) (f := χ) (g := f) (by fun_prop)
        hχasm (.of_forall fun z ↦ by simp)
  have hprodR := ENNReal.toReal_mono (by finiteness) hprod
  simp only [ENNReal.toReal_mul] at hprodR
  have hχR : (eLpNorm χ ⊤ μ).toReal ≤ M := by
    have h := ENNReal.toReal_mono (by finiteness) hχsup
    simpa only [ENNReal.toReal_ofReal hM] using h
  have hfR : (eLpNorm f 2 μ).toReal = ‖u.val.fst - v.val.fst‖ := by
    calc
      (eLpNorm f 2 μ).toReal =
          (eLpNorm (u.val.fst - v.val.fst) 2 μ).toReal := by
        congr 1
        exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
      _ = ‖u.val.fst - v.val.fst‖ := by
        simpa only [toReal_eLpNorm] using
          (Lp.norm_def (u.val.fst - v.val.fst)).symm
  calc
    (eLpNorm
      (fun z ↦ (W : Set (EuclideanSpace ℝ (Fin d))).indicator
        (fun y ↦ χ y * (u.val.fst y - v.val.fst y)) (z + a)) 2 μ).toReal ≤
        (eLpNorm p 2 μ).toReal := ENNReal.toReal_mono (hp.eLpNorm_ne_top) hFnorm
    _ ≤ (eLpNorm χ ⊤ μ).toReal * (eLpNorm f 2 μ).toReal := hprodR
    _ ≤ M * ‖u.val.fst - v.val.fst‖ := by
      rw [hfR]
      exact mul_le_mul_of_nonneg_right hχR (norm_nonneg _)


end PaperFormalization.Internal

end
