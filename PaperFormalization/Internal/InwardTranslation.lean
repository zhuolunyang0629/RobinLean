module

public import PaperFormalization.Internal.InwardTranslationRepresentatives
public import PaperFormalization.Internal.H1SmoothDensity
import PaperFormalization.Internal.InwardTranslationBounds
import PaperFormalization.Internal.InwardTranslationDensity

/-! Local inward translation in H¹, extended from smooth functions by density. -/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ContDiff

namespace PaperFormalization.Internal

/-- Local inward translation, with all geometry fixed before the H¹ input. -/
theorem inward_translation_local_estimate
    {d : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ := volume.restrict (W : Set E)
    let H := Sobolev.h1_subspace W
    Bornology.IsBounded (W : Set E) → Geometry.has_lipschitz_boundary W →
    ∀ (χ : E → ℝ) (x : E) (r : ℝ) (a : E),
    ContDiff ℝ ∞ χ → tsupport χ ⊆ Metric.ball x (r / 2) → ‖a‖ < r / 2 →
    (∀ z ∈ closure (W : Set E) ∩ Metric.ball x r,
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, z + t • a ∈ (W : Set E)) →
    ∀ u : H,
      (eLpNorm (fun z ↦ (W : Set E).indicator
        (fun y ↦ χ y * u.val.fst y) (z + a) - χ z * u.val.fst z) 2 μ).toReal ≤
      ‖a‖ * (eLpNorm (fun z ↦ χ z • u.val.snd z +
        u.val.fst z • gradient χ z) 2 μ).toReal := by
  intro E μ H hW hboundary χ x r a hχ hsχ ha hshift
  have hcχ : HasCompactSupport χ :=
    (isCompact_closedBall x (r / 2)).of_isClosed_subset (isClosed_tsupport χ)
      (hsχ.trans Metric.ball_subset_closedBall)
  exact (inwardTranslation_difference_bounds W χ a hχ hcχ).elim fun L hL ↦
    hL.elim fun K hK ↦
      (exists_denseRange_linearMap_testFunction_h1_subspace hW hboundary).elim fun e he ↦ by
        have hmem := inwardTranslation_memLp W χ a hχ hcχ
        have hsmooth (φ : TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤) :
            lpNorm (InwardTranslation.error W χ a (e φ)) 2 μ ≤
            ‖a‖ * lpNorm (InwardTranslation.localizedGradient W χ (e φ)) 2 μ :=
          inwardTranslation_of_smooth_representatives W χ x r a hχ hsχ ha hshift
            (e φ) φ (φ.contDiff.of_le (by simp)) (he.1 φ).1 (he.1 φ).2
        intro u
        exact inwardTranslation_density_passage μ
          (InwardTranslation.error W χ a) (InwardTranslation.localizedGradient W χ)
          e he.2.2 L K ‖a‖ hK.1 hK.2.1 (norm_nonneg a)
          hmem.1 hmem.2 hK.2.2.1 hK.2.2.2 hsmooth u

end PaperFormalization.Internal

end
