module

public import PaperFormalization.Internal.L2SetIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Representatives of integrable L²-valued averages

Finite-set integrability of a concrete jointly defined representative permits
Fubini on each finite set. The resulting set integrals identify the L² average
almost everywhere, without treating point evaluation as a continuous map.
-/

set_option autoImplicit false

public section

open MeasureTheory
open scoped ENNReal

namespace PaperFormalization.Internal

/-- Identify the representative of an L²-valued average by Fubini on every
measurable finite-measure set. All representative integrability premises are
explicit and must be proved for each application. -/
theorem coeFn_integral_lp_ae_eq_integral_of_integrable_restrict_prod
    {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SFinite ν]
    (v : β → Lp F 2 μ) (hv : Integrable v ν)
    (G : α × β → F)
    (hrep : ∀ᵐ y ∂ν, (fun x => v y x) =ᵐ[μ] (fun x => G (x, y)))
    (hG : ∀ s : Set α, MeasurableSet s → μ s < ⊤ →
      Integrable G ((μ.restrict s).prod ν)) :
    (fun x => (∫ y, v y ∂ν) x) =ᵐ[μ] (fun x => ∫ y, G (x, y) ∂ν) := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s _ hμs
    exact integrableOn_Lp_of_measure_ne_top (∫ y, v y ∂ν) (by norm_num) hμs.ne
  · intro s hs hμs
    exact (hG s hs hμs).integral_prod_left
  · intro s hs hμs
    rw [setIntegral_integral_lp_eq_integral_setIntegral μ ν hs hμs.ne v hv]
    calc
      (∫ y, (∫ x in s, v y x ∂μ) ∂ν) =
          ∫ y, (∫ x in s, G (x, y) ∂μ) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hrep] with y hy
        exact integral_congr_ae (ae_restrict_of_ae hy)
      _ = ∫ x in s, (∫ y, G (x, y) ∂ν) ∂μ :=
        (integral_integral_swap (f := fun x y => G (x, y)) (hG s hs hμs)).symm

end PaperFormalization.Internal

end
