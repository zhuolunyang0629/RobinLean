module

public import PaperFormalization.Frozen.H1Subspace
public import Mathlib.Analysis.Calculus.Gradient.Basic
import PaperFormalization.Internal.SmoothH1
import PaperFormalization.Internal.WeakGradientBasic

/-!
# The H¹ norm of a smooth representative

If the scalar component of an H¹ element agrees almost everywhere with an
ambient C¹ function, uniqueness identifies its vector component with the
classical gradient. The squared H¹ norm is therefore the sum of the actual
scalar-square and gradient-norm-square integrals.
-/

set_option autoImplicit false

public section

open MeasureTheory PaperFormalization.Sobolev

namespace PaperFormalization.Internal

/-- The vector component of an H¹ element represented by an ambient C¹ function
agrees almost everywhere on the domain with that function's classical gradient. -/
theorem ae_eq_gradient_of_h1_representative_of_contDiff
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (u : h1_subspace Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f)
    (huf : (u.val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) :
    (u.val.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] gradient f := by
  have hu : has_weak_gradient_on Ω u.val.fst u.val.snd := u.property
  have hfu : has_weak_gradient_on Ω f u.val.snd :=
    (has_weak_gradient_on_congr_ae huf Filter.EventuallyEq.rfl).mp hu
  exact ae_eq_of_has_weak_gradient_on hfu
    (has_weak_gradient_on_gradient_of_contDiff Ω hf)

/-- The squared norm of an H¹ element with an ambient C¹ representative equals
the sum of that representative's scalar and classical-gradient energy integrals. -/
theorem norm_sq_h1_eq_integrals_of_contDiff
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (u : h1_subspace Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f)
    (huf : (u.val.fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) :
    ‖u‖ ^ 2 =
      (∫ x, (f x) ^ 2 ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) +
        ∫ x, ‖gradient f x‖ ^ 2
          ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have hg := ae_eq_gradient_of_h1_representative_of_contDiff u hf huf
  calc
    ‖u‖ ^ 2 = ‖u.val‖ ^ 2 := rfl
    _ = (∫ x, (u.val.fst x) ^ 2
          ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) +
        ∫ x, ‖u.val.snd x‖ ^ 2
          ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      norm_sq_lp_pair_eq_integrals u.val
    _ = (∫ x, (f x) ^ 2 ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) +
        ∫ x, ‖gradient f x‖ ^ 2
          ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      congrArg₂ (· + ·)
        (integral_congr_ae (huf.fun_comp (fun r : ℝ ↦ r ^ 2)))
        (integral_congr_ae
          (hg.fun_comp (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2)))

end PaperFormalization.Internal

end
