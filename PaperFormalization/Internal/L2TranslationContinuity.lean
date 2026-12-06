module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Measure

/-!
# Translation continuity of the real L² seminorm

The literal error of translating an L² function tends to zero in the real
L² seminorm. The proof transfers continuity of measure-preserving composition
on L² classes through their almost-everywhere representative identities.
-/

set_option autoImplicit false

public section

open MeasureTheory Filter
open scoped Topology

namespace PaperFormalization.Internal

/-- Translating an L² function by a vector tending to zero gives an error
whose real L² seminorm tends to zero. The target needs only a normed additive
group structure. -/
theorem tendsto_eLpNorm_comp_add_right_sub_toReal_zero
    {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : MemLp f 2 volume) :
    Tendsto
      (fun a : EuclideanSpace ℝ (Fin d) ↦
        (eLpNorm (fun x ↦ f (x + a) - f x) 2 volume).toReal)
      (𝓝 0) (𝓝 0) := by
  let u : Lp E 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hf.toLp f
  let τ : EuclideanSpace ℝ (Fin d) →
      Lp E 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun a ↦ Lp.compMeasurePreserving (fun x ↦ x + a)
      (measurePreserving_add_right volume a) u
  let T : EuclideanSpace ℝ (Fin d) →
      C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) :=
    fun a ↦ ⟨fun x ↦ x + a, continuous_id.add continuous_const⟩
  have hT : Continuous T := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.add continuous_fst
  have hτ : Continuous τ := by
    exact Continuous.compMeasurePreservingLp
      (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ u) (g := T)
      continuous_const hT (fun a ↦ measurePreserving_add_right volume a) (by simp)
  have hτ0 : τ 0 = u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving u
      (measurePreserving_add_right volume (0 : EuclideanSpace ℝ (Fin d)))] with x hx
    change (τ 0) x = u (x + 0) at hx
    exact hx.trans (congrArg (fun z ↦ u z) (add_zero x))
  have hτrepr (a : EuclideanSpace ℝ (Fin d)) :
      (τ a : EuclideanSpace ℝ (Fin d) → E) =ᵐ[volume] (fun x ↦ f (x + a)) := by
    change Lp.compMeasurePreserving (fun x ↦ x + a)
      (measurePreserving_add_right volume a) (hf.toLp f) =ᵐ[volume] _
    rw [Lp.toLp_compMeasurePreserving]
    exact (hf.comp_measurePreserving (measurePreserving_add_right volume a)).coeFn_toLp
  have hdist (a : EuclideanSpace ℝ (Fin d)) :
      dist (τ a) u = (eLpNorm (fun x ↦ f (x + a) - f x) 2 volume).toReal := by
    rw [Lp.dist_def]
    exact congrArg ENNReal.toReal
      (eLpNorm_congr_ae ((hτrepr a).sub hf.coeFn_toLp))
  have hlim : Tendsto (fun a ↦ dist (τ a) u) (𝓝 0) (𝓝 0) := by
    simpa only [hτ0, dist_self] using
      (hτ.dist (continuous_const :
        Continuous (fun _ : EuclideanSpace ℝ (Fin d) ↦ u))).tendsto
          (0 : EuclideanSpace ℝ (Fin d))
  simpa only [hdist] using hlim

end PaperFormalization.Internal

end
