module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Weighted averages of L² translation differences

The actual measure-preserving translations form a continuous L²-valued
family. Multiplication by a continuous compactly supported kernel therefore
gives a genuine Bochner integral and its integral norm bound.
-/

set_option autoImplicit false

public section

open MeasureTheory

namespace PaperFormalization.Internal

/-- A compactly supported continuous scalar kernel gives an integrable
L²-valued average of translation differences, bounded by the corresponding
integral of norms. -/
theorem integrable_smul_l2_translate_sub_and_norm_integral_le
    {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : Continuous ρ) (hcρ : HasCompactSupport ρ) :
    let τ : EuclideanSpace ℝ (Fin d) →
        Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      fun y => Lp.compMeasurePreserving (fun x => x - y)
        (measurePreserving_sub_right volume y) u
    Integrable (fun y => ρ y • (τ y - u)) volume ∧
      Integrable (fun y => |ρ y| * ‖τ y - u‖) volume ∧
      ‖∫ y, ρ y • (τ y - u) ∂volume‖ ≤
        ∫ y, |ρ y| * ‖τ y - u‖ ∂volume := by
  let τ : EuclideanSpace ℝ (Fin d) →
      Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun y => Lp.compMeasurePreserving (fun x => x - y)
      (measurePreserving_sub_right volume y) u
  change Integrable (fun y => ρ y • (τ y - u)) volume ∧
    Integrable (fun y => |ρ y| * ‖τ y - u‖) volume ∧
    ‖∫ y, ρ y • (τ y - u) ∂volume‖ ≤
      ∫ y, |ρ y| * ‖τ y - u‖ ∂volume
  let T : EuclideanSpace ℝ (Fin d) →
      C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) :=
    fun y => ⟨fun x => x - y, continuous_id.sub continuous_const⟩
  have hT : Continuous T := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.sub continuous_fst
  have hτ : Continuous τ := by
    exact Continuous.compMeasurePreservingLp
      (f := fun _ : EuclideanSpace ℝ (Fin d) => u) (g := T)
      continuous_const hT (fun y => measurePreserving_sub_right volume y) (by simp)
  have hcont : Continuous (fun y => ρ y • (τ y - u)) :=
    hρ.smul (hτ.sub continuous_const)
  have hcompact : HasCompactSupport (fun y => ρ y • (τ y - u)) :=
    hcρ.smul_right
  have hint : Integrable (fun y => ρ y • (τ y - u)) volume :=
    hcont.integrable_of_hasCompactSupport hcompact
  refine ⟨hint, ?_, ?_⟩
  · simpa only [norm_smul, Real.norm_eq_abs] using hint.norm
  · simpa only [norm_smul, Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun y => ρ y • (τ y - u))

end PaperFormalization.Internal

end
