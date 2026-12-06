module

public import PaperFormalization.Internal.InwardTranslationFunctions
public import PaperFormalization.Internal.InwardTranslationSmooth
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.Measure

/-! Transfer of the smooth estimate through almost-everywhere representatives. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ContDiff

namespace PaperFormalization.Internal

lemma inwardTranslation_of_smooth_representatives
    {d : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (r : ℝ) (a : EuclideanSpace ℝ (Fin d))
    (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ Metric.ball x (r / 2))
    (ha : ‖a‖ < r / 2)
    (hshift : ∀ z ∈ closure (W : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.ball x r,
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, z + t • a ∈ (W : Set (EuclideanSpace ℝ (Fin d))))
    (w : Sobolev.h1_subspace W) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ 1 f)
    (hscalarRep : (w.val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))] f)
    (hgradRep : (w.val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))] gradient f) :
    lpNorm (InwardTranslation.error W χ a w) 2
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) ≤
    ‖a‖ * lpNorm (InwardTranslation.localizedGradient W χ w) 2
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume.restrict (W : Set E)
  let H := PaperFormalization.Sobolev.h1_subspace W
  let S := InwardTranslation.shifted W χ a
  let C := InwardTranslation.cutoff W χ
  let F := InwardTranslation.error W χ a
  let G := InwardTranslation.localizedGradient W χ
  have hprodRep : (fun y : E ↦ χ y * w.val.fst y) =ᵐ[μ]
      (fun y ↦ χ y * f y) :=
    Filter.EventuallyEq.mul Filter.EventuallyEq.rfl hscalarRep
  have hindRep : (W : Set E).indicator (fun y ↦ χ y * w.val.fst y) =ᵐ[volume]
      (W : Set E).indicator (fun y ↦ χ y * f y) :=
    (ae_eq_restrict_iff_indicator_ae_eq W.isOpen.measurableSet).mp hprodRep
  have hT : MeasurePreserving (fun z : E ↦ z + a) volume volume :=
    measurePreserving_add_right volume a
  have hshiftVol :
      (fun z : E ↦ (W : Set E).indicator
        (fun y ↦ χ y * w.val.fst y) (z + a)) =ᵐ[volume]
      (fun z : E ↦ (W : Set E).indicator
        (fun y ↦ χ y * f y) (z + a)) := by
    filter_upwards [hT.quasiMeasurePreserving.ae hindRep] with z hz
    exact hz
  have hshiftRep : S w =ᵐ[μ]
      (fun z : E ↦ (W : Set E).indicator (fun y ↦ χ y * f y) (z + a)) :=
    hshiftVol.restrict
  have hFrepr : F w =ᵐ[μ]
      (fun z : E ↦ (W : Set E).indicator (fun y ↦ χ y * f y) (z + a) - χ z * f z) := by
    exact hshiftRep.sub hprodRep
  have hGrep : G w =ᵐ[μ]
      (fun z : E ↦ χ z • gradient f z + f z • gradient χ z) := by
    filter_upwards [hgradRep, hscalarRep] with z hg hf
    change w.val.snd z = gradient f z at hg
    change w.val.fst z = f z at hf
    change χ z • w.val.snd z + w.val.fst z • gradient χ z = _
    exact congrArg₂ (fun (g : E) (s : ℝ) => χ z • g + s • gradient χ z) hg hf
  have hR := inward_translation_smooth_local_estimate W χ f x r a hχ
    hf hsχ ha hshift
  have hFnorm : lpNorm (F w) 2 μ = lpNorm
      (fun z : E ↦ (W : Set E).indicator (fun y ↦ χ y * f y) (z + a) - χ z * f z)
      2 μ := by
    calc
      lpNorm (F w) 2 μ = (eLpNorm (F w) 2 μ).toReal := rfl
      _ = (eLpNorm
          (fun z : E ↦ (W : Set E).indicator (fun y ↦ χ y * f y) (z + a) - χ z * f z)
          2 μ).toReal := congrArg ENNReal.toReal (eLpNorm_congr_ae hFrepr)
      _ = _ := rfl
  have hGnorm : lpNorm (G w) 2 μ =
      lpNorm (fun z : E ↦ χ z • gradient f z + f z • gradient χ z) 2 μ := by
    calc
      lpNorm (G w) 2 μ = (eLpNorm (G w) 2 μ).toReal := rfl
      _ = (eLpNorm (fun z : E ↦ χ z • gradient f z + f z • gradient χ z) 2 μ).toReal :=
        congrArg ENNReal.toReal (eLpNorm_congr_ae hGrep)
      _ = _ := rfl
  calc
    lpNorm (F w) 2 μ =
        lpNorm (fun z : E ↦ (W : Set E).indicator (fun y ↦ χ y * f y) (z + a) - χ z * f z)
          2 μ := hFnorm
    _ ≤ ‖a‖ * lpNorm (fun z : E ↦ χ z • gradient f z + f z • gradient χ z) 2 μ :=
      by simpa only [toReal_eLpNorm] using hR
    _ = ‖a‖ * lpNorm (G w) 2 μ := by rw [hGnorm]

end PaperFormalization.Internal

end
