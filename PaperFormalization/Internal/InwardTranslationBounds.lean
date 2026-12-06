module

public import PaperFormalization.Internal.InwardTranslationFunctions
import PaperFormalization.Internal.LocalizationUniform
import PaperFormalization.Internal.LocalizationPiecesShift
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Uniform bounds for differences of localized H¹ representatives. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ContDiff

namespace PaperFormalization.Internal

lemma inwardTranslation_scalar_sub_norm_le
    {d : ℕ} {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (w v : Sobolev.h1_subspace W) : ‖w.val.fst - v.val.fst‖ ≤ ‖w - v‖ := by
  have heq : (w - v).val.fst = w.val.fst - v.val.fst := by
    change (w.val - v.val).fst = w.val.fst - v.val.fst
    exact WithLp.sub_fst _ _
  calc
    ‖w.val.fst - v.val.fst‖ = ‖(w - v).val.fst‖ := congrArg norm heq.symm
    _ ≤ ‖(w - v).val‖ := WithLp.norm_fst_le _ _
    _ = ‖w - v‖ := rfl

lemma inwardTranslation_shift_difference
    {d : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (a : EuclideanSpace ℝ (Fin d))
    (M : ℝ) (hχ : Continuous χ) (hM : 0 ≤ M)
    (hχbound : ∀ z, |χ z| ≤ M) (w v : Sobolev.h1_subspace W) :
    lpNorm (InwardTranslation.shifted W χ a w - InwardTranslation.shifted W χ a v)
      2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) ≤ M * ‖w - v‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume.restrict (W : Set E)
  let H := PaperFormalization.Sobolev.h1_subspace W
  let S := InwardTranslation.shifted W χ a
  let C := InwardTranslation.cutoff W χ
  let F := InwardTranslation.error W χ a
  let G := InwardTranslation.localizedGradient W χ
  have hshiftAE (w v : H) : S w - S v =ᵐ[μ]
      (fun z : E ↦ (W : Set E).indicator
        (fun y ↦ χ y * (w.val.fst y - v.val.fst y)) (z + a)) := by
    filter_upwards [] with z
    by_cases hz : z + a ∈ (W : Set E)
    · simp [S, InwardTranslation.shifted, hz]
      ring
    · simp [S, InwardTranslation.shifted, hz]
  have hb := localization_pieces_shifted_scalar_norm_bound W χ M
    hχ hM hχbound a w v
  have hshiftBound : lpNorm
      (fun z : E ↦ (W : Set E).indicator
        (fun y ↦ χ y * (w.val.fst y - v.val.fst y)) (z + a)) 2 μ ≤
        M * ‖w.val.fst - v.val.fst‖ := by
    simpa only [toReal_eLpNorm] using hb
  calc
    lpNorm (S w - S v) 2 μ = lpNorm
        (fun z : E ↦ (W : Set E).indicator
          (fun y ↦ χ y * (w.val.fst y - v.val.fst y)) (z + a)) 2 μ :=
            inwardTranslation_lpNorm_congr_ae (hshiftAE w v)
    _ ≤ M * ‖w - v‖ := hshiftBound.trans
        (mul_le_mul_of_nonneg_left (inwardTranslation_scalar_sub_norm_le w v) hM)
private lemma inwardTranslation_cutoff_differences
    {d : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (a : EuclideanSpace ℝ (Fin d))
    (Kcut : ℝ)
    (hmulBound : ∀ w : Sobolev.h1_subspace W,
      lpNorm (InwardTranslation.cutoff W χ w) 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) +
      lpNorm (InwardTranslation.localizedGradient W χ w) 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) ≤ Kcut * ‖w‖) :
    (∀ w v, lpNorm (InwardTranslation.cutoff W χ w - InwardTranslation.cutoff W χ v)
      2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) ≤ Kcut * ‖w - v‖) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume.restrict (W : Set E)
  let H := PaperFormalization.Sobolev.h1_subspace W
  let S := InwardTranslation.shifted W χ a
  let C := InwardTranslation.cutoff W χ
  let F := InwardTranslation.error W χ a
  let G := InwardTranslation.localizedGradient W χ
  have hscalarSub (w v : H) :
      (fun z : E ↦ (w - v).val.fst z) =ᵐ[μ]
        (fun z ↦ w.val.fst z - v.val.fst z) := by
    change (fun z : E ↦ (w.val - v.val).fst z) =ᵐ[μ] _
    rw [WithLp.sub_fst]
    exact Lp.coeFn_sub w.val.fst v.val.fst
  have hcutAE (w v : H) :
      (fun z : E ↦ χ z * (w - v).val.fst z) =ᵐ[μ]
        (fun z ↦ χ z * (w.val.fst z - v.val.fst z)) := by
    exact Filter.EventuallyEq.mul Filter.EventuallyEq.rfl (hscalarSub w v)
  have hcutDifference (w v : H) :
      lpNorm (fun z : E ↦ χ z * (w.val.fst z - v.val.fst z)) 2 μ ≤
        Kcut * ‖w - v‖ := by
    have hb := hmulBound (w - v)
    have hnon : 0 ≤ (eLpNorm (G (w - v)) 2 μ).toReal := ENNReal.toReal_nonneg
    have hdirect : lpNorm (fun z : E ↦ χ z * (w - v).val.fst z) 2 μ ≤
        Kcut * ‖w - v‖ := by
      change (eLpNorm (fun z : E ↦ χ z * (w - v).val.fst z) 2 μ).toReal ≤ _
      exact (le_add_of_nonneg_right hnon).trans hb
    calc
      lpNorm (fun z : E ↦ χ z * (w.val.fst z - v.val.fst z)) 2 μ =
          lpNorm (fun z : E ↦ χ z * (w - v).val.fst z) 2 μ :=
            inwardTranslation_lpNorm_congr_ae (hcutAE w v).symm
      _ ≤ Kcut * ‖w - v‖ := hdirect
  have hCdiffAE (w v : H) : C w - C v =ᵐ[μ]
      (fun z : E ↦ χ z * (w.val.fst z - v.val.fst z)) := by
    filter_upwards [] with z
    simp [C, InwardTranslation.cutoff]
    ring
  have hCdiffBound (w v : H) : lpNorm (C w - C v) 2 μ ≤ Kcut * ‖w - v‖ := by
    calc
      lpNorm (C w - C v) 2 μ =
          lpNorm (fun z : E ↦ χ z * (w.val.fst z - v.val.fst z)) 2 μ :=
            inwardTranslation_lpNorm_congr_ae (hCdiffAE w v)
      _ ≤ Kcut * ‖w - v‖ := hcutDifference w v
  exact hCdiffBound

private lemma inwardTranslation_gradient_differences
    {d : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (a : EuclideanSpace ℝ (Fin d))
    (Kcut : ℝ)
    (hmulBound : ∀ w : Sobolev.h1_subspace W,
      lpNorm (InwardTranslation.cutoff W χ w) 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) +
      lpNorm (InwardTranslation.localizedGradient W χ w) 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) ≤ Kcut * ‖w‖) :
    (∀ w v, lpNorm (InwardTranslation.localizedGradient W χ w -
      InwardTranslation.localizedGradient W χ v) 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) ≤ Kcut * ‖w - v‖) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume.restrict (W : Set E)
  let H := PaperFormalization.Sobolev.h1_subspace W
  let S := InwardTranslation.shifted W χ a
  let C := InwardTranslation.cutoff W χ
  let F := InwardTranslation.error W χ a
  let G := InwardTranslation.localizedGradient W χ
  have hGdirect (w : H) : lpNorm (G w) 2 μ ≤ Kcut * ‖w‖ := by
    have hb := hmulBound w
    change (eLpNorm (G w) 2 μ).toReal ≤ _
    have hnon : 0 ≤ (eLpNorm (fun z : E ↦ χ z * w.val.fst z) 2 μ).toReal :=
      ENNReal.toReal_nonneg
    exact (le_add_of_nonneg_left hnon).trans hb
  have hscalarSub (w v : H) :
      (fun z : E ↦ (w - v).val.fst z) =ᵐ[μ]
        (fun z ↦ w.val.fst z - v.val.fst z) := by
    change (fun z : E ↦ (w.val - v.val).fst z) =ᵐ[μ] _
    rw [WithLp.sub_fst]
    exact Lp.coeFn_sub w.val.fst v.val.fst
  have hvectorSub (w v : H) :
      (fun z : E ↦ (w - v).val.snd z) =ᵐ[μ]
        (fun z ↦ w.val.snd z - v.val.snd z) := by
    change (fun z : E ↦ (w.val - v.val).snd z) =ᵐ[μ] _
    rw [WithLp.sub_snd]
    exact Lp.coeFn_sub w.val.snd v.val.snd
  have hGlipschitz (w v : H) :
      lpNorm (G w - G v) 2 μ ≤ Kcut * ‖w - v‖ := by
    have hdecomp : G w - G v =ᵐ[μ] G (w - v) := by
      filter_upwards [hscalarSub w v, hvectorSub w v] with z hs hv
      change (χ z • w.val.snd z + w.val.fst z • gradient χ z) -
        (χ z • v.val.snd z + v.val.fst z • gradient χ z) =
        χ z • (w - v).val.snd z + (w - v).val.fst z • gradient χ z
      rw [hs, hv, smul_sub, sub_smul]
      abel
    calc
      lpNorm (G w - G v) 2 μ = (eLpNorm (G w - G v) 2 μ).toReal := rfl
      _ = (eLpNorm (G (w - v)) 2 μ).toReal :=
        congrArg ENNReal.toReal (eLpNorm_congr_ae hdecomp)
      _ = lpNorm (G (w - v)) 2 μ := rfl
      _ ≤ Kcut * ‖w - v‖ := hGdirect (w - v)
  exact hGlipschitz

lemma inwardTranslation_multiplier_differences
    {d : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (a : EuclideanSpace ℝ (Fin d))
    (Kcut : ℝ)
    (hmulBound : ∀ w : Sobolev.h1_subspace W,
      lpNorm (InwardTranslation.cutoff W χ w) 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) +
      lpNorm (InwardTranslation.localizedGradient W χ w) 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) ≤ Kcut * ‖w‖) :
    (∀ w v, lpNorm (InwardTranslation.cutoff W χ w - InwardTranslation.cutoff W χ v)
      2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) ≤ Kcut * ‖w - v‖) ∧
    (∀ w v, lpNorm (InwardTranslation.localizedGradient W χ w -
      InwardTranslation.localizedGradient W χ v) 2 (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) ≤ Kcut * ‖w - v‖) := by
  exact ⟨inwardTranslation_cutoff_differences W χ a Kcut hmulBound,
    inwardTranslation_gradient_differences W χ a Kcut hmulBound⟩

lemma inwardTranslation_difference_bounds
    {d : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (a : EuclideanSpace ℝ (Fin d))
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) :
    ∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧
    (∀ w v, lpNorm (InwardTranslation.error W χ a w -
      InwardTranslation.error W χ a v) 2
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) ≤ L * ‖w - v‖) ∧
    (∀ w v, lpNorm (InwardTranslation.localizedGradient W χ w -
      InwardTranslation.localizedGradient W χ v) 2
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) ≤ K * ‖w - v‖) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume.restrict (W : Set E)
  let H := PaperFormalization.Sobolev.h1_subspace W
  let S := InwardTranslation.shifted W χ a
  let C := InwardTranslation.cutoff W χ
  let F := InwardTranslation.error W χ a
  let G := InwardTranslation.localizedGradient W χ
  have hSmem (w : H) : MemLp (S w) 2 μ := by
    have hp : MemLp (fun z : E ↦ χ z * w.val.fst z) 2 μ :=
      (hχ.continuous.memLp_top_of_hasCompactSupport hcχ μ).mul (Lp.memLp w.val.fst)
    have hp0 : MemLp ((W : Set E).indicator (fun z ↦ χ z * w.val.fst z)) 2 volume :=
      (memLp_indicator_iff_restrict W.isOpen.measurableSet.nullMeasurableSet).mpr hp
    exact (hp0.comp_measurePreserving (measurePreserving_add_right volume a)).restrict _
  have hmul := localization_uniform_cutoff_multiplier_bound W χ hχ hcχ
  obtain ⟨Kcut, hKcut, hmulBound⟩ := hmul
  obtain ⟨M, hMbound⟩ := hχ.continuous.bounded_above_of_compact_support hcχ
  have hM : 0 ≤ M := le_trans (norm_nonneg (χ 0)) (hMbound 0)
  have hχbound (z : E) : |χ z| ≤ M := by
    simpa only [Real.norm_eq_abs] using hMbound z
  have htwo : (1 : ENNReal) ≤ 2 := by norm_num
  have hCG := inwardTranslation_multiplier_differences W χ a Kcut hmulBound
  have hCdiffBound := hCG.1
  have hGlipschitz := hCG.2
  have hshiftDifference := inwardTranslation_shift_difference W χ a M hχ.continuous hM hχbound
  have hFlipschitz (w v : H) :
      lpNorm (F w - F v) 2 μ ≤ (M + Kcut) * ‖w - v‖ := by
    have hdecomp : F w - F v =ᵐ[μ] (S w - S v) - (C w - C v) := by
      filter_upwards [] with z
      simp [F, InwardTranslation.error, S, C]
      ring
    rw [inwardTranslation_lpNorm_congr_ae hdecomp]
    calc
      lpNorm (S w - S v - (C w - C v)) 2 μ ≤
          lpNorm (S w - S v) 2 μ + lpNorm (C w - C v) 2 μ :=
        lpNorm_sub_le ((hSmem w).sub (hSmem v)) htwo
      _ ≤ M * ‖w - v‖ + Kcut * ‖w - v‖ :=
        add_le_add (hshiftDifference w v) (hCdiffBound w v)
      _ = (M + Kcut) * ‖w - v‖ := by ring
  exact ⟨M + Kcut, Kcut, add_nonneg hM hKcut.le, hKcut.le, hFlipschitz, hGlipschitz⟩

end PaperFormalization.Internal

end
