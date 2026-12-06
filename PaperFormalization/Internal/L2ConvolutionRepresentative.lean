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
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

/-!
# Representatives of weighted L² translation averages

An arbitrary continuous compactly supported scalar kernel gives an integrable
L²-valued translation average. Its representative agrees almost everywhere
with the literal pointwise integral, without positivity or mass normalization.
-/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

/-- A compactly weighted average of actual L² translations is integrable,
and its representative is almost everywhere the pointwise convolution integral. -/
theorem integrable_smul_l2_translate_and_coeFn_integral_ae_eq
    {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : Continuous ρ) (hcρ : HasCompactSupport ρ) :
    let τ : EuclideanSpace ℝ (Fin d) →
        Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      fun y => Lp.compMeasurePreserving (fun x => x - y)
        (measurePreserving_sub_right volume y) u
    Integrable (fun y => ρ y • τ y) volume ∧
      (fun x => (∫ y, ρ y • τ y ∂volume) x) =ᵐ[volume]
        (fun x => ∫ y, ρ y • u (x - y) ∂volume) := by
  let τ : EuclideanSpace ℝ (Fin d) →
      Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun y => Lp.compMeasurePreserving (fun x => x - y)
      (measurePreserving_sub_right volume y) u
  let v : EuclideanSpace ℝ (Fin d) →
      Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun y => ρ y • τ y
  let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → F :=
    fun p => ρ p.2 • u (p.1 - p.2)
  have hρ_int : Integrable ρ volume := hρ.integrable_of_hasCompactSupport hcρ
  have hdiff : Integrable (fun y => ρ y • (τ y - u)) volume :=
    (integrable_smul_l2_translate_sub_and_norm_integral_le u hρ hcρ).1
  have hv : Integrable v volume := by
    have hsum : Integrable (fun y => ρ y • (τ y - u) + ρ y • u) volume :=
      hdiff.add (hρ_int.smul_const u)
    simpa only [v, smul_sub, sub_add_cancel] using hsum
  have hrep : ∀ᵐ y ∂volume,
      (fun x => v y x) =ᵐ[volume] (fun x => G (x, y)) := by
    apply Filter.Eventually.of_forall
    intro y
    filter_upwards [Lp.coeFn_smul (ρ y) (τ y),
      Lp.coeFn_compMeasurePreserving u (measurePreserving_sub_right volume y)]
      with x hsmul htrans
    calc
      v y x = ρ y • τ y x := hsmul
      _ = ρ y • u (x - y) := congrArg (fun z : F => ρ y • z) htrans
      _ = G (x, y) := rfl
  have hG : ∀ s : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet s →
      volume s < ⊤ → Integrable G ((volume.restrict s).prod volume) := by
    intro s _ hs
    have hu_int : Integrable (fun x => u x) (volume.restrict s) :=
      integrableOn_Lp_of_measure_ne_top u (by norm_num) hs.ne
    have hdiff_prod := integrable_smul_l2_translate_sub_prod_restrict
      (Lp.memLp u) hρ_int s hs
    have hfull_prod : Integrable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          ρ p.1 • u (p.2 - p.1)) (volume.prod (volume.restrict s)) := by
      have hsum : Integrable
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
            ρ p.1 • (u (p.2 - p.1) - u p.2) + ρ p.1 • u p.2)
          (volume.prod (volume.restrict s)) :=
        hdiff_prod.add (hρ_int.smul_prod hu_int)
      simpa only [smul_sub, sub_add_cancel] using hsum
    exact hfull_prod.swap
  refine ⟨hv, ?_⟩
  exact coeFn_integral_lp_ae_eq_integral_of_integrable_restrict_prod
    volume volume v hv G hrep hG

end PaperFormalization.Internal

end
