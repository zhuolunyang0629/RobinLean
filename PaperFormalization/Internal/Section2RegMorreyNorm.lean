module

public import PaperFormalization.Frozen.WeakGradient
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Positivity

set_option autoImplicit false

public section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace PaperFormalization.Internal

/-- The finite ℓᵖ quantity is bounded by the sum, including infinite entries. -/
theorem section2_morrey_sum_rpow_le {ι : Type*} (s : Finset ι)
    (a : ℝ≥0∞) (b : ι → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (a ^ p + ∑ i ∈ s, b i ^ p) ^ (1 / p) ≤ a + ∑ i ∈ s, b i := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hsum : ∑ i ∈ s, b i ^ p ≤ (∑ i ∈ s, b i) ^ p := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      simp only [Finset.sum_insert his]
      exact (add_le_add le_rfl ih).trans
        (ENNReal.add_rpow_le_rpow_add (b i) (∑ j ∈ s, b j) hp)
  exact (ENNReal.rpow_le_rpow (add_le_add le_rfl hsum) (by positivity)).trans
    (ENNReal.rpow_add_rpow_le_add a (∑ i ∈ s, b i) hp)

/-- The componentwise Evans norm is bounded by the scalar norm plus n times the vector norm. -/
theorem section2_morrey_wpNorm_le {n : ℕ} (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (p : ℝ≥0∞) (hp : 1 ≤ p.toReal) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hg : MemLp g p (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))))) :
    (eLpNorm u p (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) ^ p.toReal +
      ∑ i : Fin n, eLpNorm (fun x => g x i) p
        (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) ^ p.toReal) ^ (1 / p.toReal) ≤
    eLpNorm u p (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) +
      (n : ℝ≥0∞) * eLpNorm g p (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) := by
  let μ := volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))
  have hb (i : Fin n) : eLpNorm (fun x => g x i) p μ ≤ eLpNorm g p μ := by
    apply eLpNorm_mono
    · exact (show Continuous (fun z : EuclideanSpace ℝ (Fin n) => z i) from PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp_aestronglyMeasurable
        hg.aestronglyMeasurable
    · intro x
      exact PiLp.norm_apply_le (g x) i
  calc
    _ ≤ eLpNorm u p μ + ∑ i : Fin n, eLpNorm (fun x => g x i) p μ :=
      section2_morrey_sum_rpow_le Finset.univ _ _ hp
    _ ≤ eLpNorm u p μ + ∑ _i : Fin n, eLpNorm g p μ :=
      add_le_add le_rfl (Finset.sum_le_sum (fun i _ => hb i))
    _ = _ := by simp [μ, Finset.sum_const, nsmul_eq_mul]
end PaperFormalization.Internal
