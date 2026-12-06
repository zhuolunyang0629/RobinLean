module

public import PaperFormalization.Frozen.WeakGradient
public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Sets.Opens
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform cutoff and inward-translation localization estimates

The multiplier bound is uniform over the H¹ unit ball. A local inward shift
then gives one open neighborhood on which every translated localized pair has
a weak gradient.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev
open scoped ContDiff

namespace PaperFormalization.Internal

/-- A compactly supported smooth multiplier is bounded on H¹ by a constant
chosen independently of the input element. -/
theorem localization_uniform_cutoff_multiplier_bound
    {d : ℕ}
    (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (χ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : h1_subspace W,
      (eLpNorm (fun x ↦ χ x * u.val.fst x) 2
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))))).toReal +
      (eLpNorm (fun x ↦ χ x • u.val.snd x +
        u.val.fst x • gradient χ x) 2
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ C * ‖u‖ := by
  let μ := volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hgrad_cont : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hχ1.continuous_fderiv one_ne_zero)
  have hgrad_compact : HasCompactSupport (gradient χ) :=
    (hcχ.fderiv ℝ).comp_left
      (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)
  have hχtop : MemLp χ ⊤ μ := hχ.continuous.memLp_top_of_hasCompactSupport hcχ μ
  have hgradtop : MemLp (gradient χ) ⊤ μ :=
    hgrad_cont.memLp_top_of_hasCompactSupport hgrad_compact μ
  have hχ1u (u : h1_subspace W) : MemLp (fun x ↦ χ x • u.val.snd x) 2 μ :=
    hχtop.smul (Lp.memLp u.val.snd)
  have hgrad0 (u : h1_subspace W) : MemLp (fun x ↦ u.val.fst x • gradient χ x) 2 μ :=
    (Lp.memLp u.val.fst).smul hgradtop
  let A : ℝ := lpNorm χ ⊤ μ
  let B : ℝ := lpNorm (gradient χ) ⊤ μ
  have hA : 0 ≤ A := by simp [A]
  have hB : 0 ≤ B := by simp [B]
  refine ⟨2 * A + B + 1, by positivity, ?_⟩
  intro u
  have hm0 : eLpNorm (fun x ↦ χ x * u.val.fst x) 2 μ ≤
      eLpNorm χ ⊤ μ * eLpNorm (u.val.fst) 2 μ := by
    simpa using
      eLpNorm_le_eLpNorm_top_mul_eLpNorm
        (p := 2) (b := (· * ·)) (c := 1) (f := χ)
        (g := fun x ↦ u.val.fst x) (by fun_prop)
        hχtop.aestronglyMeasurable
        (.of_forall fun x ↦ by simp)
  have hm1 : eLpNorm (fun x ↦ χ x • u.val.snd x) 2 μ ≤
      eLpNorm χ ⊤ μ * eLpNorm (u.val.snd) 2 μ :=
    eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hχtop.aestronglyMeasurable
  have hm2 : eLpNorm (fun x ↦ u.val.fst x • gradient χ x) 2 μ ≤
      eLpNorm (u.val.fst) 2 μ * eLpNorm (gradient χ) ⊤ μ := by
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_top
      2 (fun s : ℝ => fun v : EuclideanSpace ℝ (Fin d) => s • v) 1
      continuous_smul hgradtop.aestronglyMeasurable
      (.of_forall fun x ↦ by simpa using! nnnorm_smul_le (u.val.fst x) (gradient χ x))
  have hfst : ‖u.val.fst‖ ≤ ‖u‖ := by
    calc
      ‖u.val.fst‖ ≤ ‖u.val‖ := WithLp.norm_fst_le (Lp ℝ 2 μ) u.val
      _ = ‖u‖ := rfl
  have hsnd : ‖u.val.snd‖ ≤ ‖u‖ := by
    calc
      ‖u.val.snd‖ ≤ ‖u.val‖ := WithLp.norm_snd_le (Lp ℝ 2 μ) u.val
      _ = ‖u‖ := rfl
  have hscalar0 : (eLpNorm (fun x ↦ χ x * u.val.fst x) 2 μ).toReal ≤
      A * ‖u.val.fst‖ := by
    have hm0' := ENNReal.toReal_mono (by finiteness) hm0
    simp only [ENNReal.toReal_mul] at hm0'
    rw [← Lp.norm_def (u.val.fst)] at hm0'
    simpa only [A, toReal_eLpNorm] using hm0'
  have hscalar : (eLpNorm (fun x ↦ χ x * u.val.fst x) 2 μ).toReal ≤ A * ‖u‖ :=
    hscalar0.trans (mul_le_mul_of_nonneg_left hfst hA)
  have hpart10 : (eLpNorm (fun x ↦ χ x • u.val.snd x) 2 μ).toReal ≤
      A * ‖u.val.snd‖ := by
    have hm1' := ENNReal.toReal_mono (by finiteness) hm1
    simp only [ENNReal.toReal_mul] at hm1'
    rw [← Lp.norm_def (u.val.snd)] at hm1'
    simpa only [A, toReal_eLpNorm] using hm1'
  have hpart1 : (eLpNorm (fun x ↦ χ x • u.val.snd x) 2 μ).toReal ≤ A * ‖u‖ :=
    hpart10.trans (mul_le_mul_of_nonneg_left hsnd hA)
  have hpart20 : (eLpNorm (fun x ↦ u.val.fst x • gradient χ x) 2 μ).toReal ≤
      ‖u.val.fst‖ * B := by
    have hm2' := ENNReal.toReal_mono (by finiteness) hm2
    simp only [ENNReal.toReal_mul] at hm2'
    rw [← Lp.norm_def (u.val.fst)] at hm2'
    simpa only [B, toReal_eLpNorm] using hm2'
  have hpart20' : (eLpNorm (fun x ↦ u.val.fst x • gradient χ x) 2 μ).toReal ≤
      B * ‖u.val.fst‖ := by
    calc
      (eLpNorm (fun x ↦ u.val.fst x • gradient χ x) 2 μ).toReal ≤
          ‖u.val.fst‖ * B := hpart20
      _ = B * ‖u.val.fst‖ := mul_comm _ _
  have hpart2 : (eLpNorm (fun x ↦ u.val.fst x • gradient χ x) 2 μ).toReal ≤ B * ‖u‖ :=
    hpart20'.trans (mul_le_mul_of_nonneg_left hfst hB)
  have hsum :
      eLpNorm (fun x ↦ χ x • u.val.snd x + u.val.fst x • gradient χ x) 2 μ ≤
        eLpNorm (fun x ↦ χ x • u.val.snd x) 2 μ +
          eLpNorm (fun x ↦ u.val.fst x • gradient χ x) 2 μ :=
    eLpNorm_add_le (by norm_num : (1 : ENNReal) ≤ 2)
  have hvector : (eLpNorm (fun x ↦ χ x • u.val.snd x +
      u.val.fst x • gradient χ x) 2 μ).toReal ≤ (A + B) * ‖u‖ := by
    have hχ1u_mem := hχ1u u
    have hgrad0_mem := hgrad0 u
    have hsum_ne := ENNReal.add_ne_top.mpr
      ⟨hχ1u_mem.eLpNorm_ne_top, hgrad0_mem.eLpNorm_ne_top⟩
    have hsum' := ENNReal.toReal_mono hsum_ne hsum
    rw [ENNReal.toReal_add hχ1u_mem.eLpNorm_ne_top hgrad0_mem.eLpNorm_ne_top] at hsum'
    have hbound := add_le_add hpart1 hpart2
    calc
      (eLpNorm (fun x ↦ χ x • u.val.snd x + u.val.fst x • gradient χ x) 2 μ).toReal
          ≤ A * ‖u‖ + B * ‖u‖ := hsum'.trans hbound
      _ = (A + B) * ‖u‖ := by ring
  calc
    (eLpNorm (fun x ↦ χ x * u.val.fst x) 2 μ).toReal +
        (eLpNorm (fun x ↦ χ x • u.val.snd x + u.val.fst x • gradient χ x) 2 μ).toReal
      ≤ A * ‖u‖ + (A + B) * ‖u‖ := add_le_add hscalar hvector
    _ ≤ (2 * A + B + 1) * ‖u‖ := by
      have hu := norm_nonneg u
      nlinarith [mul_nonneg hA hu, mul_nonneg hB hu]

end PaperFormalization.Internal

end
