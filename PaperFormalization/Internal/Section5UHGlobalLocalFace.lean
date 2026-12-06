module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-!
# Localising the global face term

The global inclusion-face integral of the Robin identity reduces to the local face integral once
the traces are identified almost everywhere and the test trace vanishes off the face.
-/

set_option autoImplicit false

public section

open Set Metric Filter
open scoped Topology

namespace PaperFormalization.Internal

section Face

open MeasureTheory

/-- The face term of the global identity, localised: if the inclusion trace is `vMinus`, the
outer-phase test trace is `G`, `G` vanishes off `Γ ⊆ S` and equals `Φ` on `Γ`, and on `Γ` the outer
trace is `TW` and `c = vMinus`, then the global face integral over `S` is the local one over `Γ`. -/
theorem section5UH_face_term {n : ℕ} (H : Measure (EuclideanSpace ℝ (Fin n)))
    (S Γ : Set (EuclideanSpace ℝ (Fin n))) (hSm : MeasurableSet S) (hΓm : MeasurableSet Γ)
    (hΓS : Γ ⊆ S) {A B Tv TW G Φ c vMinus : EuclideanSpace ℝ (Fin n) → ℝ}
    (hB : B =ᵐ[H.restrict S] vMinus) (hTv : Tv =ᵐ[H.restrict S] G) (hA : A =ᵐ[H.restrict Γ] TW)
    (hGzero : ∀ x ∈ S, x ∉ Γ → G x = 0) (hGΦ : ∀ x ∈ Γ, G x = Φ x)
    (hc : ∀ x ∈ Γ, c x = vMinus x) :
    ∫ x, (A x - B x) * Tv x ∂H.restrict S = ∫ x in Γ, (TW x - c x) * Φ x ∂H := by
  calc ∫ x, (A x - B x) * Tv x ∂H.restrict S = ∫ x in S, (A x - vMinus x) * G x ∂H := by
        refine integral_congr_ae ?_
        filter_upwards [hB, hTv] with x h1 h2
        rw [h1, h2]
    _ = ∫ x in Γ, (A x - vMinus x) * G x ∂H := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSm hΓS ?_
        rintro x ⟨hxS, hxΓ⟩
        rw [hGzero x hxS hxΓ, mul_zero]
    _ = ∫ x in Γ, (TW x - c x) * Φ x ∂H := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem hΓm, hA] with x hx hxA
        rw [hxA, hGΦ x hx, hc x hx]

end Face

end PaperFormalization.Internal

end
