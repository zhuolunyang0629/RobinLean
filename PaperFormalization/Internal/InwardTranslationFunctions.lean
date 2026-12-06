module

public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Topology.Algebra.Support
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum

/-! Localized H¹ representatives and their L² membership. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ContDiff

namespace PaperFormalization.Internal

lemma inwardTranslation_lpNorm_congr_ae
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ENNReal} {f g : α → E} (h : f =ᵐ[μ] g) :
    lpNorm f p μ = lpNorm g p μ := by
  change (eLpNorm f p μ).toReal = (eLpNorm g p μ).toReal
  rw [eLpNorm_congr_ae h]

namespace InwardTranslation
variable {d : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (a : EuclideanSpace ℝ (Fin d))

@[expose] noncomputable def shifted (w : Sobolev.h1_subspace W) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun z ↦ (W : Set (EuclideanSpace ℝ (Fin d))).indicator
    (fun y ↦ χ y * w.val.fst y) (z + a)
@[expose] noncomputable def cutoff (w : Sobolev.h1_subspace W) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun z ↦ χ z * w.val.fst z
@[expose] noncomputable def error (w : Sobolev.h1_subspace W) : EuclideanSpace ℝ (Fin d) → ℝ :=
  shifted W χ a w - cutoff W χ w
@[expose] noncomputable def localizedGradient (w : Sobolev.h1_subspace W) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun z ↦ χ z • w.val.snd z + w.val.fst z • gradient χ z
end InwardTranslation
lemma inwardTranslation_memLp
    {d : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (a : EuclideanSpace ℝ (Fin d))
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) :
    (∀ w, MemLp (InwardTranslation.error W χ a w) 2
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))))) ∧
    (∀ w, MemLp (InwardTranslation.localizedGradient W χ w) 2
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume.restrict (W : Set E)
  let H := PaperFormalization.Sobolev.h1_subspace W
  let S := InwardTranslation.shifted W χ a
  let C := InwardTranslation.cutoff W χ
  let F := InwardTranslation.error W χ a
  let G := InwardTranslation.localizedGradient W χ
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hgradχcont : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hχ1.continuous_fderiv one_ne_zero)
  have hgradχcompact : HasCompactSupport (gradient χ) :=
    (hcχ.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ E).symm)
  have hχmem : MemLp χ ⊤ μ :=
    hχ.continuous.memLp_top_of_hasCompactSupport hcχ μ
  have hgradχmem : MemLp (gradient χ) ⊤ μ :=
    hgradχcont.memLp_top_of_hasCompactSupport hgradχcompact μ
  have hSmem (w : H) : MemLp (S w) 2 μ := by
    have hp : MemLp (fun z : E ↦ χ z * w.val.fst z) 2 μ :=
      hχmem.mul (Lp.memLp w.val.fst)
    have hp0 : MemLp
        ((W : Set E).indicator (fun z ↦ χ z * w.val.fst z)) 2 volume :=
      (memLp_indicator_iff_restrict W.isOpen.measurableSet.nullMeasurableSet).mpr hp
    have hT : MeasurePreserving (fun z : E ↦ z + a) volume volume :=
      measurePreserving_add_right volume a
    have hshifted : MemLp (fun z : E ↦
        (W : Set E).indicator (fun y ↦ χ y * w.val.fst y) (z + a)) 2 volume := by
      exact hp0.comp_measurePreserving hT
    exact hshifted.restrict _
  have hCmem (w : H) : MemLp (C w) 2 μ := by
    exact hχmem.mul (Lp.memLp w.val.fst)
  have hGmem (w : H) : MemLp (G w) 2 μ := by
    exact (hχmem.smul (Lp.memLp w.val.snd)).add
      ((Lp.memLp w.val.fst).smul hgradχmem)
  exact ⟨fun w ↦ (hSmem w).sub (hCmem w), hGmem⟩

end PaperFormalization.Internal

end
