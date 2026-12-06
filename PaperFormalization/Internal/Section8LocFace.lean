module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic.Ring

/-!
# Localising the weighted global face term

Variable-weight analogue of `section5UH_face_term`: the weight `w` is the same function on both
sides, so the face integral over `S` reduces to the local face integral over `Γ`.
-/

set_option autoImplicit false

public section

open Set Metric Filter
open scoped Topology

namespace PaperFormalization.Internal

section Face

open MeasureTheory

/-- The weighted face term of the global identity, localised (variable-weight version of
`section5UH_face_term`). -/
theorem section8Loc_face_term {n : ℕ} (H : Measure (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (S Γ : Set (EuclideanSpace ℝ (Fin n))) (hSm : MeasurableSet S) (hΓm : MeasurableSet Γ)
    (hΓS : Γ ⊆ S) {A B Tv TW G Φ c vMinus : EuclideanSpace ℝ (Fin n) → ℝ}
    (hB : B =ᵐ[H.restrict S] vMinus) (hTv : Tv =ᵐ[H.restrict S] G) (hA : A =ᵐ[H.restrict Γ] TW)
    (hGzero : ∀ x ∈ S, x ∉ Γ → G x = 0) (hGΦ : ∀ x ∈ Γ, G x = Φ x)
    (hc : ∀ x ∈ Γ, c x = vMinus x) :
    ∫ x, w x * ((A x - B x) * Tv x) ∂H.restrict S =
      ∫ x in Γ, w x * ((TW x - c x) * Φ x) ∂H := by
  calc ∫ x, w x * ((A x - B x) * Tv x) ∂H.restrict S
        = ∫ x in S, w x * ((A x - vMinus x) * G x) ∂H := by
        refine integral_congr_ae ?_
        filter_upwards [hB, hTv] with x h1 h2
        rw [h1, h2]
    _ = ∫ x in Γ, w x * ((A x - vMinus x) * G x) ∂H := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSm hΓS ?_
        rintro x ⟨hxS, hxΓ⟩
        rw [hGzero x hxS hxΓ, mul_zero, mul_zero]
    _ = ∫ x in Γ, w x * ((TW x - c x) * Φ x) ∂H := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem hΓm, hA] with x hx hxA
        rw [hxA, hGΦ x hx, hc x hx]

end Face

end PaperFormalization.Internal

end
