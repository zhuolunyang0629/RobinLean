module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import PaperFormalization.Internal.LpWeightedTranslation
import PaperFormalization.Internal.L2IntegralRepresentative
import PaperFormalization.Internal.L2TranslationProduct
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Representatives of weighted L² translation-difference averages

The Bochner average of actual L² translation differences agrees almost
everywhere with the literal pointwise integral. Product integrability on
finite-measure sets is derived from L² membership and kernel integrability.
-/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

/-- The representative of a compactly weighted L² translation-difference
average is almost everywhere the integral of the pointwise differences. -/
theorem coeFn_integral_smul_l2_translate_sub_ae_eq_integral
    {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : Continuous ρ) (hcρ : HasCompactSupport ρ) :
    let τ : EuclideanSpace ℝ (Fin d) →
        Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      fun y => Lp.compMeasurePreserving (fun x => x - y)
        (measurePreserving_sub_right volume y) u
    (fun x => (∫ y, ρ y • (τ y - u) ∂volume) x) =ᵐ[volume]
      (fun x => ∫ y, ρ y • (u (x - y) - u x) ∂volume) := by
  let τ : EuclideanSpace ℝ (Fin d) →
      Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun y => Lp.compMeasurePreserving (fun x => x - y)
      (measurePreserving_sub_right volume y) u
  let v : EuclideanSpace ℝ (Fin d) →
      Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun y => ρ y • (τ y - u)
  let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → F :=
    fun p => ρ p.2 • (u (p.1 - p.2) - u p.1)
  have hv : Integrable v volume :=
    (integrable_smul_l2_translate_sub_and_norm_integral_le u hρ hcρ).1
  have hρ_int : Integrable ρ volume := hρ.integrable_of_hasCompactSupport hcρ
  have hrep : ∀ᵐ y ∂volume,
      (fun x => v y x) =ᵐ[volume] (fun x => G (x, y)) := by
    apply Filter.Eventually.of_forall
    intro y
    filter_upwards [Lp.coeFn_smul (ρ y) (τ y - u), Lp.coeFn_sub (τ y) u,
      Lp.coeFn_compMeasurePreserving u (measurePreserving_sub_right volume y)]
      with x hsmul hsub htrans
    calc
      v y x = ρ y • ((τ y - u) x) := hsmul
      _ = ρ y • (τ y x - u x) := congrArg (fun z : F => ρ y • z) hsub
      _ = ρ y • (u (x - y) - u x) :=
        congrArg (fun z : F => ρ y • (z - u x)) htrans
      _ = G (x, y) := rfl
  have hG : ∀ s : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet s →
      volume s < ⊤ → Integrable G ((volume.restrict s).prod volume) := by
    intro s _ hs
    exact (integrable_smul_l2_translate_sub_prod_restrict
      (Lp.memLp u) hρ_int s hs).swap
  exact coeFn_integral_lp_ae_eq_integral_of_integrable_restrict_prod
    volume volume v hv G hrep hG

end PaperFormalization.Internal

end
