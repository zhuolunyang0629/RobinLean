module

public import PaperFormalization.Frozen.H1Subspace
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Continuous square-integrable forcing on the frozen H1 space -/

set_option autoImplicit false

public section
open MeasureTheory
open PaperFormalization
namespace PaperFormalization.Internal
local notation "E" => (fun d : ℕ => EuclideanSpace ℝ (Fin d))
local notation "O" => (fun d : ℕ => TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))

/-- Square-integrable forcing defines a continuous functional on the frozen H¹ space. -/
theorem section5_linfty_exists_forcing_form
    (d : ℕ) (R : ℝ) (F : E d → E d) (G : E d → ℝ)
    (hF : MemLp F 2 (volume.restrict (Metric.ball 0 R)))
    (hG : MemLp G 2 (volume.restrict (Metric.ball 0 R))) :
    let B : O d := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    ∃ L : ↥(Sobolev.h1_subspace B) →L[ℝ] ℝ, ∀ z,
      L z = (∫ t, inner ℝ (F t) (z.val.snd t) ∂volume.restrict (Metric.ball 0 R)) -
        (∫ t, G t * z.val.fst t ∂volume.restrict (Metric.ball 0 R)) := by
  intro B
  let m := volume.restrict (Metric.ball (0 : E d) R)
  let H := ↥(Sobolev.h1_subspace B)
  let P : H →L[ℝ] Lp ℝ 2 m :=
    (WithLp.fstL 2 ℝ _ _).comp (Sobolev.h1_subspace B).toSubmodule.subtypeL
  let D : H →L[ℝ] Lp (E d) 2 m :=
    (WithLp.sndL 2 ℝ _ _).comp (Sobolev.h1_subspace B).toSubmodule.subtypeL
  let L : H →L[ℝ] ℝ :=
    (innerSL ℝ (hF.toLp F)).comp D - (innerSL ℝ (hG.toLp G)).comp P
  have hL (z : H) : L z =
      (∫ t, inner ℝ (F t) (z.val.snd t) ∂m) - (∫ t, G t * z.val.fst t ∂m) := by
    change inner ℝ (hF.toLp F) (z.val.snd) - inner ℝ (hG.toLp G) (z.val.fst) = _
    rw [L2.inner_def, L2.inner_def]
    congr 1
    · apply integral_congr_ae
      filter_upwards [hF.coeFn_toLp] with t ht
      rw [ht]
    · apply integral_congr_ae
      filter_upwards [hG.coeFn_toLp] with t ht
      rw [ht, Real.inner_apply]
  exact ⟨L, hL⟩

end PaperFormalization.Internal

end
